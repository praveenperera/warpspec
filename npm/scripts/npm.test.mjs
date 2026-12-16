// Integration tests for npm/scripts/npm.mjs version checking, bumping and rollback
// Run with: node --test npm/scripts/npm.test.mjs

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";

const NPM_MJS = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "npm.mjs");
const PLATFORMS = ["linux-x64-gnu", "linux-arm64-gnu", "darwin-arm64", "darwin-x64", "win32-x64-msvc"];

/**
 * Builds a minimal offline Cargo + npm workspace that exercises npm.mjs without touching the repo
 * @param {{
 *   rootCargoToml?: (base: string) => string,
 *   lirCargoToml?: string,
 *   internCargoToml?: string,
 *   mainPkgPatch?: (pkg: Record<string, unknown>) => void,
 * }} [opts]
 */
function makeWorkspace(opts = {}) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "warpspec-npm-test-"));
  const write = (/** @type {string} */ rel, /** @type {string} */ content) => {
    const full = path.join(dir, rel);
    fs.mkdirSync(path.dirname(full), { recursive: true });
    fs.writeFileSync(full, content);
  };

  fs.mkdirSync(path.join(dir, "npm/scripts"), { recursive: true });
  fs.copyFileSync(NPM_MJS, path.join(dir, "npm/scripts/npm.mjs"));

  const baseCargoToml = `[workspace]
resolver = "3"
members = ["cli", "gen", "intern", "lir"]

[workspace.package]
version = "0.2.1"
edition = "2024"

[workspace.dependencies]
warpspec-intern = { path = "intern", version = "0.2.1" }
warpspec-lir = { path = "lir", version = "=0.2.1" }
`;
  write("Cargo.toml", opts.rootCargoToml ? opts.rootCargoToml(baseCargoToml) : baseCargoToml);

  write(
    "cli/Cargo.toml",
    `[package]
name = "warpspec"
version.workspace = true
edition.workspace = true

[dependencies]
warpspec-intern = { workspace = true }
warpspec-lir = { workspace = true }
`
  );
  write("cli/src/main.rs", "fn main() {}\n");

  write(
    "gen/Cargo.toml",
    `[package]
name = "warpspec-gen"
version.workspace = true
edition.workspace = true

[dependencies]
warpspec-lir = { workspace = true }
`
  );
  write("gen/src/main.rs", "fn main() {}\n");

  write(
    "intern/Cargo.toml",
    opts.internCargoToml ??
      `[package]
name = "warpspec-intern"
version = "0.2.1"
edition.workspace = true
`
  );
  write("intern/src/lib.rs", "pub const X: i32 = 1;\n");

  write(
    "lir/Cargo.toml",
    opts.lirCargoToml ??
      `[package]
name = "warpspec-lir"
version.workspace = true
edition.workspace = true
`
  );
  write("lir/src/lib.rs", "pub const Y: i32 = 2;\n");

  write(
    "xtask/Cargo.toml",
    `[package]
name = "xtask"
version = "0.1.0"
edition = "2024"

[workspace]

[dependencies]
warpspec-lir = { path = "../lir" }
`
  );
  write("xtask/src/main.rs", "fn main() {}\n");

  /** @type {Record<string, string>} */
  const optionalDependencies = {};
  for (const p of PLATFORMS) {
    optionalDependencies[`@warpspec/${p}`] = "0.2.1";
    write(
      `npm/packages/${p}/package.json`,
      `${JSON.stringify({ name: `@warpspec/${p}`, version: "0.2.1" }, null, 2)}\n`
    );
  }
  /** @type {Record<string, unknown>} */
  const mainPkg = { name: "warpspec", version: "0.2.1", optionalDependencies };
  if (opts.mainPkgPatch) opts.mainPkgPatch(mainPkg);
  write("npm/packages/warpspec/package.json", `${JSON.stringify(mainPkg, null, 2)}\n`);

  // generate valid initial lockfiles offline
  const genRoot = spawnSync("cargo", ["generate-lockfile", "--offline"], { cwd: dir, encoding: "utf8" });
  assert.equal(genRoot.status, 0, `root lockfile failed: ${genRoot.stderr}`);
  const genXtask = spawnSync(
    "cargo",
    ["generate-lockfile", "--offline", "--manifest-path", path.join(dir, "xtask/Cargo.toml")],
    { cwd: dir, encoding: "utf8" }
  );
  assert.equal(genXtask.status, 0, `xtask lockfile failed: ${genXtask.stderr}`);

  const trackedFiles = [
    "Cargo.toml",
    "Cargo.lock",
    "xtask/Cargo.lock",
    "npm/packages/warpspec/package.json",
    ...PLATFORMS.map((p) => `npm/packages/${p}/package.json`),
  ];

  return {
    dir,
    run: (/** @type {string[]} */ args) =>
      spawnSync(process.execPath, [path.join(dir, "npm/scripts/npm.mjs"), ...args], {
        cwd: dir,
        encoding: "utf8",
      }),
    read: (/** @type {string} */ rel) => fs.readFileSync(path.join(dir, rel), "utf8"),
    exists: (/** @type {string} */ rel) => fs.existsSync(path.join(dir, rel)),
    remove: (/** @type {string} */ rel) => fs.rmSync(path.join(dir, rel)),
    snapshot: () =>
      Object.fromEntries(
        trackedFiles.map((f) => {
          const full = path.join(dir, f);
          return [f, fs.existsSync(full) ? fs.readFileSync(full, "utf8") : null];
        })
      ),
    cleanup: () => fs.rmSync(dir, { recursive: true, force: true }),
  };
}

describe("npm.mjs TOML parsing, pin scoping and rollback", () => {
  it("catches missing version on quoted key + literal path and leaves files untouched", () => {
    const ws = makeWorkspace({
      rootCargoToml: (s) =>
        s.replace('warpspec-lir = { path = "lir", version = "=0.2.1" }', "'warpspec-lir' = { path = 'lir' }"),
    });
    try {
      const before = ws.snapshot();
      const check = ws.run(["check-versions", "v0.2.1"]);
      assert.notEqual(check.status, 0);
      assert.match(check.stderr, /gives warpspec-lir no version/);

      const bump = ws.run(["version", "0.2.2"]);
      assert.notEqual(bump.status, 0);
      assert.match(bump.stderr, /gives warpspec-lir no version/);
      assert.deepEqual(ws.snapshot(), before);
    } finally {
      ws.cleanup();
    }
  });

  it("accepts trailing comments on version.workspace = true and bumps cleanly", () => {
    const ws = makeWorkspace({
      lirCargoToml: `[package]
name = "warpspec-lir"
version.workspace = true # use the root version
edition.workspace = true
`,
    });
    try {
      const check = ws.run(["check-versions", "v0.2.1"]);
      assert.equal(check.status, 0, check.stderr);

      const bump = ws.run(["version", "0.2.2"]);
      assert.equal(bump.status, 0, bump.stderr);
      assert.match(ws.read("Cargo.toml"), /version = "0\.2\.2"/);
      assert.match(ws.read("Cargo.toml"), /warpspec-lir = \{ path = "lir", version = "=0\.2\.2" \}/);
      assert.equal(JSON.parse(ws.read("npm/packages/warpspec/package.json")).version, "0.2.2");
    } finally {
      ws.cleanup();
    }
  });

  it("handles quoted keys, literal strings, inline workspace tables and subtables", () => {
    const ws = makeWorkspace({
      rootCargoToml: (s) =>
        s.replace(
          'warpspec-lir = { path = "lir", version = "=0.2.1" }',
          "'warpspec-lir' = { path = 'lir', version = '=0.2.1' } # pinned"
        ),
      lirCargoToml: `[package]
name = "warpspec-lir"
version = { workspace = true } # inline table form
edition.workspace = true
`,
    });
    try {
      assert.equal(ws.run(["check-versions", "v0.2.1"]).status, 0);
      const bump = ws.run(["version", "0.2.2"]);
      assert.equal(bump.status, 0, bump.stderr);
      assert.match(ws.read("Cargo.toml"), /'warpspec-lir' = \{ path = 'lir', version = '=0\.2\.2' \} # pinned/);
    } finally {
      ws.cleanup();
    }
  });

  it("preserves exact pins on workspace crates with independent versions", () => {
    const ws = makeWorkspace({
      rootCargoToml: (s) =>
        s.replace('warpspec-intern = { path = "intern", version = "0.2.1" }', 'warpspec-intern = { path = "intern", version = "=0.2.1" }'),
    });
    try {
      const check = ws.run(["check-versions", "v0.2.1"]);
      assert.equal(check.status, 0, check.stderr);

      const bump = ws.run(["version", "0.2.2"]);
      assert.equal(bump.status, 0, bump.stderr);
      const cargo = ws.read("Cargo.toml");
      assert.match(cargo, /warpspec-intern = \{ path = "intern", version = "=0\.2\.1" \}/);
      assert.match(cargo, /warpspec-lir = \{ path = "lir", version = "=0\.2\.2" \}/);
      assert.equal(JSON.parse(ws.read("npm/packages/warpspec/package.json")).version, "0.2.2");
    } finally {
      ws.cleanup();
    }
  });

  it("moves a standalone crate's dev-dependency pins with its version", () => {
    const ws = makeWorkspace({
      rootCargoToml: (s) =>
        s.replace('warpspec-intern = { path = "intern", version = "0.2.1" }', 'warpspec-intern = { path = "intern", version = "=0.2.1" }'),
      internCargoToml: `[package]
name = "warpspec-intern"
version = "0.2.1"
edition.workspace = true

[dev-dependencies]
warpspec-lir = { path = "../lir", version = "=0.2.1" }
`,
    });
    try {
      const check = ws.run(["check-versions", "v0.2.1"]);
      assert.equal(check.status, 0, check.stderr);

      const bump = ws.run(["version", "0.2.2"]);
      assert.equal(bump.status, 0, bump.stderr);
      const intern = ws.read("intern/Cargo.toml");
      assert.match(intern, /^version = "0\.2\.2"$/m);
      assert.match(intern, /warpspec-lir = \{ path = "\.\.\/lir", version = "=0\.2\.2" \}/);
    } finally {
      ws.cleanup();
    }
  });

  it("preserves exact pins on unrelated registry dependencies", () => {
    const ws = makeWorkspace({
      rootCargoToml: (s) => `${s}itoa = { version = "=1.0.18" }\n`,
    });
    try {
      const check = ws.run(["check-versions", "v0.2.1"]);
      assert.equal(check.status, 0, check.stderr);

      const bump = ws.run(["version", "0.2.2"]);
      assert.equal(bump.status, 0, bump.stderr);
      const cargo = ws.read("Cargo.toml");
      assert.match(cargo, /itoa = \{ version = "=1\.0\.18" \}/);
      assert.match(cargo, /warpspec-lir = \{ path = "lir", version = "=0\.2\.2" \}/);
    } finally {
      ws.cleanup();
    }
  });

  it("restores Cargo.toml, lockfiles and every npm manifest when post-write verification fails", () => {
    const ws = makeWorkspace({
      mainPkgPatch: (pkg) => {
        pkg.dependencies = { "unexpected-runtime-dep": "1.0.0" };
      },
    });
    try {
      const before = ws.snapshot();
      const bump = ws.run(["version", "0.2.2"]);
      assert.notEqual(bump.status, 0);
      assert.match(bump.stderr, /runtime dependencies/);
      assert.match(bump.stderr, /all files were restored/);
      assert.deepEqual(ws.snapshot(), before);
    } finally {
      ws.cleanup();
    }
  });

  it("deletes an xtask lockfile the failed bump created", () => {
    const ws = makeWorkspace({
      mainPkgPatch: (pkg) => {
        pkg.dependencies = { "bad-dependency": "1.0.0" };
      },
    });
    try {
      ws.remove("xtask/Cargo.lock");
      const before = ws.snapshot();
      assert.equal(before["xtask/Cargo.lock"], null);
      const bump = ws.run(["version", "0.3.0-rc.1"]);
      assert.equal(bump.status, 1, bump.stderr);
      assert.match(bump.stderr, /runtime dependencies/);
      assert.match(bump.stderr, /all files were restored/);
      assert.equal(ws.exists("xtask/Cargo.lock"), false);
      assert.deepEqual(ws.snapshot(), before);
    } finally {
      ws.cleanup();
    }
  });
});
