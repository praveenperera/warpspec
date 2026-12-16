#!/usr/bin/env node
// @ts-check
// Versions, stages, checks and publishes the warpspec npm packages, with no dependencies
// beyond Node 18 or newer, npm, cargo, tar and (for prepare's Windows archive) unzip
//
//   node npm/scripts/npm.mjs version X.Y.Z          set the crates' and every package's version
//   node npm/scripts/npm.mjs check-versions [vX.Y.Z] the packages agree with the crates (and tag)
//   node npm/scripts/npm.mjs stage TARGET DIR       copy DIR's warpspec (.exe on Windows) into
//                                                    TARGET's package, plus the license files
//   node npm/scripts/npm.mjs prepare vX.Y.Z         stage every target from that GitHub release
//   node npm/scripts/npm.mjs smoke [--cache-dir D]  pack, install and run the host's packages
//   node npm/scripts/npm.mjs publish [--dry-run]    publish what prepare staged, skipping
//                                                    versions npm already has

import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const PACKAGES = path.join(ROOT, "npm/packages");
const MAIN = "warpspec";
// the platform packages live under a scope, since npm's spam check refuses some unscoped names
const SCOPE = "@warpspec";
const REPO = "praveenperera/warpspec";
const BINARIES = ["warpspec"];
const LICENSES = ["LICENSE", "THIRD_PARTY_LICENSES.md"];
const PREPARED = path.join(PACKAGES, ".prepared.json");

/**
 * Release targets, matching release.yml: the package directory each one fills, its archive's
 * extension, its executables' suffix and the executable format `checkFormat` expects
 * @typedef {{ dir: string, archive: "tar.gz" | "zip", exe: string, format: string }} Target
 * @type {Record<string, Target>}
 */
const TARGETS = {
  "x86_64-unknown-linux-gnu": { dir: "linux-x64-gnu", archive: "tar.gz", exe: "", format: "linux-x86_64" },
  "aarch64-unknown-linux-gnu": { dir: "linux-arm64-gnu", archive: "tar.gz", exe: "", format: "linux-aarch64" },
  "aarch64-apple-darwin": { dir: "darwin-arm64", archive: "tar.gz", exe: "", format: "macos-arm64" },
  "x86_64-apple-darwin": { dir: "darwin-x64", archive: "tar.gz", exe: "", format: "macos-x86_64" },
  "x86_64-pc-windows-msvc": { dir: "win32-x64-msvc", archive: "zip", exe: ".exe", format: "windows-x86_64" },
};

/** `target`'s settings, failing on a target the release doesn't build */
function target(/** @type {string | undefined} */ name) {
  const t = name && Object.hasOwn(TARGETS, name) ? TARGETS[name] : undefined;
  if (!t) die(`expected a target, one of ${Object.keys(TARGETS).join(", ")}, not ${name || "nothing"}`);
  return t;
}

const WINDOWS = process.platform === "win32";

class FatalError extends Error {}

/** @param {string} msg @returns {never} */
function die(msg) {
  throw new FatalError(msg);
}

/**
 * spawnSync, except that on Windows npm, npx and other .cmd scripts, which only a shell runs,
 * go through cmd.exe with every argument quoted
 * @template {import("node:child_process").SpawnSyncOptions} O
 * @param {string} cmd @param {string[]} args @param {O} opts
 */
function spawn(cmd, args, opts) {
  if (!WINDOWS || !/^(npm|npx)$|\.cmd$/i.test(cmd)) return spawnSync(cmd, args, opts);
  const quote = (/** @type {string} */ a) => {
    // cmd.exe expands % and ends a quoted argument at ", even inside quotes
    if (/["%]/.test(a)) die(`cannot pass ${a} through cmd.exe`);
    return `"${a}"`;
  };
  // a quoted "npm" makes npm.cmd's %~dp0 the current directory, so a bare name stays bare; a
  // quoted path with its .cmd extension resolves as it should
  const command = /^[\w-]+$/.test(cmd) ? cmd : quote(cmd);
  return spawnSync([command, ...args.map(quote)].join(" "), [], { ...opts, shell: true });
}

/**
 * Runs a command, failing on a non-zero exit
 * @param {string} cmd @param {string[]} args @param {import("node:child_process").SpawnSyncOptions} [opts]
 */
function run(cmd, args, opts = {}) {
  const res = spawn(cmd, args, { stdio: "inherit", ...opts });
  if (res.error) die(`${cmd}: ${res.error.message}`);
  if (res.status !== 0) die(`${cmd} ${args.join(" ")} exited ${res.status ?? res.signal}`);
  return res;
}

/** @param {string} cmd @param {string[]} args @param {import("node:child_process").SpawnSyncOptions} [opts] */
function output(cmd, args, opts = {}) {
  return String(run(cmd, args, { stdio: ["ignore", "pipe", "inherit"], ...opts }).stdout);
}

/** @param {string} file */
function readJson(file) {
  return JSON.parse(fs.readFileSync(file, "utf8"));
}

/** @param {string} file @param {unknown} value */
function writeJson(file, value) {
  fs.writeFileSync(file, `${JSON.stringify(value, null, 2)}\n`);
}

/** @param {string} file */
function sha256(file) {
  return createHash("sha256").update(fs.readFileSync(file)).digest("hex");
}

/** @param {string} dir */
function manifestPath(dir) {
  return path.join(PACKAGES, dir, "package.json");
}

const platformDirs = () => Object.values(TARGETS).map((t) => t.dir);

/** The npm name of the platform package in `npm/packages/<dir>` */
const platformPackage = (/** @type {string} */ dir) => `${SCOPE}/${dir}`;

/** `vX.Y.Z` or `X.Y.Z` as `X.Y.Z` */
function parseVersion(/** @type {string | undefined} */ v) {
  const version = (v || "").replace(/^v/, "");
  if (!/^\d+\.\d+\.\d+(-[0-9A-Za-z.-]+)?$/.test(version)) {
    die(`${v || "(none)"} is not a version such as 0.2.0 or v0.2.0`);
  }
  return version;
}

/** The workspace crates' versions, as cargo reads them */
function crateVersions() {
  const meta = JSON.parse(
    output("cargo", ["metadata", "--no-deps", "--format-version", "1", "--locked"], { cwd: ROOT })
  );
  /** @type {Record<string, string>} */
  const out = {};
  for (const p of meta.packages) out[p.name] = p.version;
  return out;
}

/**
 * @typedef {{ kind: "table", entries: Map<string, TomlNode> }} TomlTable
 * @typedef {{ kind: "array", items: TomlNode[] }} TomlArray
 * @typedef {{ kind: "string", value: string, start: number, end: number, quote: '"' | "'" }} TomlString
 * @typedef {{ kind: "boolean", value: boolean, start: number, end: number }} TomlBool
 * @typedef {{ kind: "scalar", raw: string, start: number, end: number }} TomlScalar
 * @typedef {TomlTable | TomlArray | TomlString | TomlBool | TomlScalar} TomlNode
 */

/**
 * Minimal TOML parser covering tables, arrays of tables, inline tables, dotted and quoted
 * keys, basic/literal/multiline strings, booleans, arrays and comments, keeping source spans
 * on string values so `setVersion` rewrites only the exact parsed nodes
 * @param {string} text @param {string} file @returns {TomlTable}
 */
function parseToml(text, file) {
  let i = text.startsWith("\uFEFF") ? 1 : 0;
  const len = text.length;

  /** @param {string} msg @returns {never} */
  const fail = (msg) => {
    const line = text.slice(0, i).split("\n").length;
    die(`${file}:${line}: invalid TOML: ${msg}`);
  };

  const skipSpace = () => {
    while (i < len && (text[i] === " " || text[i] === "\t")) i++;
  };

  const skipWsAndComments = () => {
    while (i < len) {
      const c = text[i];
      if (c === " " || c === "\t" || c === "\r" || c === "\n") {
        i++;
      } else if (c === "#") {
        while (i < len && text[i] !== "\n") i++;
      } else {
        break;
      }
    }
  };

  const skipLineTail = () => {
    skipSpace();
    if (i < len && text[i] === "#") {
      while (i < len && text[i] !== "\n") i++;
    }
    if (i < len) {
      if (text[i] === "\r" && text[i + 1] === "\n") i += 2;
      else if (text[i] === "\n") i++;
      else fail(`unexpected character ${JSON.stringify(text[i])}`);
    }
  };

  /** @param {number} digits */
  const readHex = (digits) => {
    const hex = text.slice(i, i + digits);
    if (hex.length !== digits || !/^[0-9A-Fa-f]+$/.test(hex)) fail(`expected ${digits} hex digits`);
    i += digits;
    const code = Number.parseInt(hex, 16);
    if (code > 0x10ffff || (code >= 0xd800 && code <= 0xdfff)) fail(`invalid Unicode scalar U+${hex}`);
    return String.fromCodePoint(code);
  };

  /** @param {boolean} multiline @returns {TomlString} */
  const readBasicString = (multiline) => {
    const start = i;
    i += multiline ? 3 : 1;
    if (multiline) {
      if (text[i] === "\r" && text[i + 1] === "\n") i += 2;
      else if (text[i] === "\n") i++;
    }
    let value = "";
    while (i < len) {
      if (multiline && text.startsWith('"""', i)) {
        i += 3;
        // TOML allows one or two extra quotes immediately before the closing delimiter
        let extra = 0;
        while (extra < 2 && text[i] === '"') {
          value += '"';
          i++;
          extra++;
        }
        return { kind: "string", value, start, end: i, quote: '"' };
      }
      const c = text[i];
      if (!multiline && c === '"') {
        i++;
        return { kind: "string", value, start, end: i, quote: '"' };
      }
      if (!multiline && (c === "\n" || c === "\r")) fail("unterminated basic string");
      if (c === "\\") {
        i++;
        if (i >= len) fail("unterminated escape sequence");
        const esc = text[i];
        if (multiline && (esc === " " || esc === "\t" || esc === "\r" || esc === "\n")) {
          while (i < len && (text[i] === " " || text[i] === "\t")) i++;
          if (text[i] === "\r" && text[i + 1] === "\n") i += 2;
          else if (text[i] === "\n") i++;
          else fail("expected newline after line-ending backslash");
          while (i < len && (text[i] === " " || text[i] === "\t" || text[i] === "\r" || text[i] === "\n")) i++;
          continue;
        }
        i++;
        switch (esc) {
          case '"': value += '"'; break;
          case "\\": value += "\\"; break;
          case "b": value += "\b"; break;
          case "f": value += "\f"; break;
          case "n": value += "\n"; break;
          case "r": value += "\r"; break;
          case "t": value += "\t"; break;
          case "e": value += "\x1b"; break;
          case "x": value += readHex(2); break;
          case "u": value += readHex(4); break;
          case "U": value += readHex(8); break;
          default: fail(`unknown escape \\${esc}`);
        }
      } else {
        value += c;
        i++;
      }
    }
    fail("unterminated basic string");
  };

  /** @param {boolean} multiline @returns {TomlString} */
  const readLiteralString = (multiline) => {
    const start = i;
    i += multiline ? 3 : 1;
    if (multiline) {
      if (text[i] === "\r" && text[i + 1] === "\n") i += 2;
      else if (text[i] === "\n") i++;
    }
    let value = "";
    while (i < len) {
      if (multiline && text.startsWith("'''", i)) {
        i += 3;
        let extra = 0;
        while (extra < 2 && text[i] === "'") {
          value += "'";
          i++;
          extra++;
        }
        return { kind: "string", value, start, end: i, quote: "'" };
      }
      const c = text[i];
      if (!multiline && c === "'") {
        i++;
        return { kind: "string", value, start, end: i, quote: "'" };
      }
      if (!multiline && (c === "\n" || c === "\r")) fail("unterminated literal string");
      value += c;
      i++;
    }
    fail("unterminated literal string");
  };

  /** @returns {string} */
  const readKeyPart = () => {
    skipSpace();
    if (text[i] === '"') return readBasicString(false).value;
    if (text[i] === "'") return readLiteralString(false).value;
    const start = i;
    while (i < len && /[A-Za-z0-9_-]/.test(text[i])) i++;
    if (i === start) fail("expected a key");
    return text.slice(start, i);
  };

  /** @returns {string[]} */
  const readKeyPath = () => {
    const parts = [readKeyPart()];
    while (true) {
      skipSpace();
      if (text[i] !== ".") break;
      i++;
      parts.push(readKeyPart());
    }
    return parts;
  };

  /** @param {TomlTable} base @param {string[]} keys @returns {TomlTable} */
  const ensureTable = (base, keys) => {
    let cur = base;
    for (const key of keys) {
      let next = cur.entries.get(key);
      if (!next) {
        next = { kind: "table", entries: new Map() };
        cur.entries.set(key, next);
      } else if (next.kind === "array") {
        const last = next.items[next.items.length - 1];
        if (!last || last.kind !== "table") fail(`expected table array at ${key}`);
        next = last;
      } else if (next.kind !== "table") {
        fail(`expected table at ${key}`);
      }
      cur = next;
    }
    return cur;
  };

  /** @returns {TomlNode} */
  const readValue = () => {
    skipSpace();
    if (text.startsWith('"""', i)) return readBasicString(true);
    if (text[i] === '"') return readBasicString(false);
    if (text.startsWith("'''", i)) return readLiteralString(true);
    if (text[i] === "'") return readLiteralString(false);
    if (text[i] === "{") {
      i++;
      /** @type {TomlTable} */
      const tbl = { kind: "table", entries: new Map() };
      while (true) {
        skipWsAndComments();
        if (text[i] === "}") {
          i++;
          return tbl;
        }
        const keys = readKeyPath();
        skipSpace();
        if (text[i] !== "=") fail("expected '=' in inline table");
        i++;
        const val = readValue();
        const target = ensureTable(tbl, keys.slice(0, -1));
        target.entries.set(keys[keys.length - 1], val);
        skipWsAndComments();
        if (text[i] === ",") {
          i++;
        } else if (text[i] === "}") {
          i++;
          return tbl;
        } else {
          fail("expected ',' or '}' in inline table");
        }
      }
    }
    if (text[i] === "[") {
      i++;
      /** @type {TomlNode[]} */
      const items = [];
      while (true) {
        skipWsAndComments();
        if (text[i] === "]") {
          i++;
          return { kind: "array", items };
        }
        items.push(readValue());
        skipWsAndComments();
        if (text[i] === ",") {
          i++;
        } else if (text[i] === "]") {
          i++;
          return { kind: "array", items };
        } else {
          fail("expected ',' or ']' in array");
        }
      }
    }
    const start = i;
    while (i < len && !/[#,\[\]{}\r\n]/.test(text[i])) i++;
    const raw = text.slice(start, i).trimEnd();
    if (!raw) fail("expected a value");
    const end = start + raw.length;
    if (raw === "true") return { kind: "boolean", value: true, start, end };
    if (raw === "false") return { kind: "boolean", value: false, start, end };
    return { kind: "scalar", raw, start, end };
  };

  /** @type {TomlTable} */
  const root = { kind: "table", entries: new Map() };
  let current = root;
  while (true) {
    skipWsAndComments();
    if (i >= len) break;
    if (text[i] === "[") {
      if (text[i + 1] === "[") {
        i += 2;
        const keys = readKeyPath();
        skipSpace();
        if (text[i] !== "]" || text[i + 1] !== "]") fail("expected ']]'");
        i += 2;
        skipLineTail();
        const parent = ensureTable(root, keys.slice(0, -1));
        const last = keys[keys.length - 1];
        let arr = parent.entries.get(last);
        if (!arr) {
          arr = { kind: "array", items: [] };
          parent.entries.set(last, arr);
        } else if (arr.kind !== "array") {
          fail(`expected array of tables at ${last}`);
        }
        /** @type {TomlTable} */
        const entry = { kind: "table", entries: new Map() };
        arr.items.push(entry);
        current = entry;
      } else {
        i++;
        const keys = readKeyPath();
        skipSpace();
        if (text[i] !== "]") fail("expected ']'");
        i++;
        skipLineTail();
        current = ensureTable(root, keys);
      }
    } else {
      const keys = readKeyPath();
      skipSpace();
      if (text[i] !== "=") fail("expected '='");
      i++;
      const val = readValue();
      skipLineTail();
      const target = ensureTable(current, keys.slice(0, -1));
      target.entries.set(keys[keys.length - 1], val);
    }
  }
  return root;
}

/**
 * Looks up a nested key path in a parsed TOML table
 * @param {TomlTable} root @param {...string} keys @returns {TomlNode | undefined}
 */
function tomlGet(root, ...keys) {
  /** @type {TomlNode | undefined} */
  let cur = root;
  for (const key of keys) {
    if (!cur || cur.kind !== "table") return undefined;
    cur = cur.entries.get(key);
  }
  return cur;
}

/**
 * @typedef {{
 *   name: string,
 *   manifest: string,
 *   version?: string,
 *   versionSpan?: { start: number, end: number, quote: '"' | "'" },
 *   inheritsWorkspace: boolean,
 *   ownVersion?: string,
 *   manifestError?: string,
 * }} WorkspacePin
 */

/**
 * Reads `[package].version` from a member Cargo.toml: either workspace-inherited or an
 * explicit version string
 * @param {string} manifest
 * @returns {{ inheritsWorkspace: boolean, ownVersion?: string, manifestError?: string }}
 */
function readMemberVersion(manifest) {
  if (!fs.existsSync(manifest)) {
    return { inheritsWorkspace: false, manifestError: `${manifest} does not exist` };
  }
  const parsed = parseToml(fs.readFileSync(manifest, "utf8"), manifest);
  const ver = tomlGet(parsed, "package", "version");
  if (ver?.kind === "table") {
    const ws = ver.entries.get("workspace");
    if (ws?.kind === "boolean" && ws.value === true) {
      return { inheritsWorkspace: true };
    }
  }
  if (ver?.kind === "string") {
    return { inheritsWorkspace: false, ownVersion: ver.value };
  }
  return { inheritsWorkspace: false, manifestError: `${manifest} has no version` };
}

/**
 * Each path entry of [workspace.dependencies] in parsed `cargoToml`, paired with whether its
 * member manifest inherits the workspace version or spells out its own
 * @param {TomlTable} cargoToml
 * @returns {WorkspacePin[]}
 */
function workspacePins(cargoToml) {
  const deps = tomlGet(cargoToml, "workspace", "dependencies");
  if (!deps || deps.kind !== "table") return [];
  /** @type {WorkspacePin[]} */
  const pins = [];
  for (const [name, spec] of deps.entries) {
    if (spec.kind !== "table") continue;
    const pathNode = spec.entries.get("path");
    if (!pathNode || pathNode.kind !== "string") continue;
    const manifest = path.join(ROOT, pathNode.value, "Cargo.toml");
    const verNode = spec.entries.get("version");
    const version = verNode?.kind === "string" ? verNode.value : undefined;
    const versionSpan =
      verNode?.kind === "string" ? { start: verNode.start, end: verNode.end, quote: verNode.quote } : undefined;
    pins.push({ name, manifest, version, versionSpan, ...readMemberVersion(manifest) });
  }
  return pins;
}

/**
 * What a crate's pin must be: `=want`, as every published warpspec crate moves together; a
 * crate that spells out its own version (one `warpspec check` builds outside the workspace)
 * must spell out `want`
 * @param {WorkspacePin} pin @param {string} want
 */
function pinProblem(pin, want) {
  if (pin.version === undefined) return `Cargo.toml's [workspace.dependencies] gives ${pin.name} no version`;
  if (pin.manifestError) return pin.manifestError;
  if (pin.version !== `=${want}`) return `Cargo.toml pins ${pin.name} at ${pin.version}, not =${want}`;
  if (!pin.inheritsWorkspace && pin.ownVersion !== want) {
    return `${path.relative(ROOT, pin.manifest)} is ${pin.ownVersion ?? "unversioned"}, not ${want}`;
  }
  return undefined;
}

/**
 * The spelled-out versions in the manifests of the crates that cannot inherit the workspace's
 * (`[package].version`, and the `version` each of their path dependencies on another pinned
 * crate carries), as spans to rewrite and the problems they have against `want`
 * @param {WorkspacePin[]} pins @param {string} want
 */
function standaloneVersions(pins, want) {
  const names = new Set(pins.map((p) => p.name));
  /** @type {{ file: string, text: string, edits: { start: number, end: number, replacement: string }[] }[]} */
  const files = [];
  /** @type {string[]} */
  const problems = [];
  for (const pin of pins) {
    if (pin.inheritsWorkspace || pin.manifestError) continue;
    const text = fs.readFileSync(pin.manifest, "utf8");
    const parsed = parseToml(text, pin.manifest);
    const rel = path.relative(ROOT, pin.manifest);
    /** @type {{ start: number, end: number, replacement: string }[]} */
    const edits = [];
    const own = tomlGet(parsed, "package", "version");
    if (own?.kind === "string") {
      edits.push({ start: own.start, end: own.end, replacement: `${own.quote}${want}${own.quote}` });
    }
    for (const section of ["dependencies", "build-dependencies", "dev-dependencies"]) {
      const deps = tomlGet(parsed, section);
      if (!deps || deps.kind !== "table") continue;
      for (const [name, spec] of deps.entries) {
        if (!names.has(name) || spec.kind !== "table") continue;
        const ver = spec.entries.get("version");
        if (ver?.kind !== "string") {
          problems.push(`${rel} gives its path dependency ${name} no version`);
          continue;
        }
        if (ver.value !== `=${want}`) problems.push(`${rel} pins ${name} at ${ver.value}, not =${want}`);
        edits.push({ start: ver.start, end: ver.end, replacement: `${ver.quote}=${want}${ver.quote}` });
      }
    }
    files.push({ file: pin.manifest, text, edits });
  }
  return { files, problems };
}

/**
 * The Cargo.lock files beside the crates that build outside the workspace (host's), which
 * `warpspec check` builds against with `--locked`
 * @param {WorkspacePin[]} pins
 */
function standaloneLocks(pins) {
  return pins
    .filter((p) => !p.inheritsWorkspace && !p.manifestError)
    .map((p) => path.join(path.dirname(p.manifest), "Cargo.lock"))
    .filter((f) => fs.existsSync(f));
}

/** The version `lock` records for the package `name`, if it lists one */
function lockedVersion(/** @type {string} */ lock, /** @type {string} */ name) {
  const m = lock.match(new RegExp(`\\r?\\n\\[\\[package\\]\\]\\r?\\nname = "${name}"\\r?\\nversion = "([^"]*)"`));
  return m ? m[1] : undefined;
}

/** Every mismatch between the crates, the packages and `want` */
function versionProblems(/** @type {string} */ want) {
  const problems = [];
  const cargoTomlPath = path.join(ROOT, "Cargo.toml");
  const cargoToml = parseToml(fs.readFileSync(cargoTomlPath, "utf8"), cargoTomlPath);
  const pins = workspacePins(cargoToml);
  if (pins.length === 0) problems.push("Cargo.toml's [workspace.dependencies] lists no crates");
  for (const pin of pins) {
    const problem = pinProblem(pin, want);
    if (problem) problems.push(problem);
  }
  problems.push(...standaloneVersions(pins, want).problems);
  const crates = crateVersions();
  // cargo metadata --locked accepts a lockfile whose workspace entries are stale
  const lock = fs.readFileSync(path.join(ROOT, "Cargo.lock"), "utf8");
  for (const name of BINARIES) {
    if (crates[name] !== want) problems.push(`crate ${name} is ${crates[name] ?? "missing"}`);
  }
  for (const name of [...BINARIES, ...pins.map((p) => p.name)]) {
    const locked = lockedVersion(lock, name);
    if (locked !== want) problems.push(`Cargo.lock has ${name} at ${locked ?? "no version"}`);
  }
  for (const file of standaloneLocks(pins)) {
    const text = fs.readFileSync(file, "utf8");
    for (const { name } of pins) {
      const locked = lockedVersion(text, name);
      if (locked !== undefined && locked !== want) {
        problems.push(`${path.relative(ROOT, file)} has ${name} at ${locked}`);
      }
    }
  }
  for (const dir of platformDirs()) {
    const pkg = readJson(manifestPath(dir));
    if (pkg.name !== platformPackage(dir)) problems.push(`${dir}/package.json is named ${pkg.name}`);
    if (pkg.version !== want) problems.push(`${pkg.name} is ${pkg.version}`);
  }
  const main = readJson(manifestPath(MAIN));
  if (main.version !== want) problems.push(`${MAIN} is ${main.version}`);
  const deps = main.optionalDependencies || {};
  const expected = platformDirs().map(platformPackage);
  for (const name of expected) {
    if (deps[name] !== want) problems.push(`${MAIN} depends on ${name}@${deps[name] ?? "nothing"}`);
  }
  for (const name of Object.keys(deps)) {
    if (!expected.includes(name)) problems.push(`${MAIN} depends on ${name}, which no target builds`);
  }
  if (main.dependencies && Object.keys(main.dependencies).length) {
    problems.push(`${MAIN} has runtime dependencies; its shim needs none`);
  }
  return problems;
}

function checkVersions(/** @type {string | undefined} */ tag) {
  const want = tag ? parseVersion(tag) : readJson(manifestPath(MAIN)).version;
  const problems = versionProblems(want);
  if (problems.length) {
    die(
      `expected ${want} everywhere:\n  ${problems.join("\n  ")}\nrun: node npm/scripts/npm.mjs version ${want}`
    );
  }
  console.log(`warpspec crates and npm packages are all ${want}`);
}

/**
 * Applies non-overlapping `[start, end)` replacements to `text`
 * @param {string} text @param {{ start: number, end: number, replacement: string }[]} edits
 */
function applyEdits(text, edits) {
  const ordered = [...edits].sort((a, b) => b.start - a.start);
  let out = text;
  let lastStart = Infinity;
  for (const edit of ordered) {
    if (edit.end > lastStart) die("overlapping edits while rewriting Cargo.toml");
    out = out.slice(0, edit.start) + edit.replacement + out.slice(edit.end);
    lastStart = edit.start;
  }
  return out;
}

function setVersion(/** @type {string | undefined} */ v) {
  const version = parseVersion(v);
  const cargoTomlPath = path.join(ROOT, "Cargo.toml");
  const text = fs.readFileSync(cargoTomlPath, "utf8");
  const cargoToml = parseToml(text, cargoTomlPath);

  const wsVersion = tomlGet(cargoToml, "workspace", "package", "version");
  if (!wsVersion || wsVersion.kind !== "string") {
    die("found no version in Cargo.toml's [workspace.package]");
  }

  // validate every workspace dependency entry before modifying any file on disk
  const pins = workspacePins(cargoToml);
  const preflight = [];
  if (pins.length === 0) preflight.push("Cargo.toml's [workspace.dependencies] lists no crates");
  for (const pin of pins) {
    if (pin.version === undefined) {
      preflight.push(`Cargo.toml's [workspace.dependencies] gives ${pin.name} no version`);
    } else if (pin.manifestError) {
      preflight.push(pin.manifestError);
    } else if (!pin.version.startsWith("=")) {
      preflight.push(`Cargo.toml pins ${pin.name} at ${pin.version}, not an exact =version`);
    }
  }
  if (preflight.length) {
    die(`cannot set version to ${version}:\n  ${preflight.join("\n  ")}`);
  }

  // rewrite [workspace.package].version and every pin, and the spelled-out versions of the
  // crates that build outside the workspace, leaving registry dependencies untouched
  /** @type {{ start: number, end: number, replacement: string }[]} */
  const edits = [{ start: wsVersion.start, end: wsVersion.end, replacement: `${wsVersion.quote}${version}${wsVersion.quote}` }];
  for (const pin of pins) {
    if (pin.versionSpan) {
      edits.push({
        start: pin.versionSpan.start,
        end: pin.versionSpan.end,
        replacement: `${pin.versionSpan.quote}=${version}${pin.versionSpan.quote}`,
      });
    }
  }
  const updated = applyEdits(text, edits);
  const standalone = standaloneVersions(pins, version).files;
  const standaloneLockFiles = standaloneLocks(pins);

  const lockFile = path.join(ROOT, "Cargo.lock");
  const xtaskManifest = path.join(ROOT, "xtask", "Cargo.toml");
  const xtaskLockFile = path.join(ROOT, "xtask", "Cargo.lock");
  const npmFiles = [MAIN, ...platformDirs()].map(manifestPath);
  // a missing file snapshots as `null`: cargo may create it during the bump (xtask's
  // lockfile, say), so rollback deletes it rather than leaving it at the failed version
  const trackedFiles = [
    cargoTomlPath,
    lockFile,
    xtaskLockFile,
    ...standalone.map((f) => f.file),
    ...standaloneLockFiles,
    ...npmFiles,
  ];
  const snapshots = trackedFiles.map((file) => ({
    file,
    bytes: fs.existsSync(file) ? fs.readFileSync(file) : null,
  }));
  const restoreAll = () => {
    for (const { file, bytes } of snapshots) {
      if (bytes === null) fs.rmSync(file, { force: true });
      else fs.writeFileSync(file, bytes);
    }
  };

  try {
    fs.writeFileSync(cargoTomlPath, updated);
    for (const f of standalone) fs.writeFileSync(f.file, applyEdits(f.text, f.edits));
    // rewrites only the workspace crates' entries in Cargo.lock, offline when the registry
    // cache allows it
    if (!cargoOfflineFirst(["update", "--workspace"])) {
      die("cargo update --workspace failed");
    }
    // host/ is its own workspace whose lockfile pins warpspec-intern and warpspec-store by
    // path, so resolving it refreshes their entries and the runner build's --locked holds
    for (const lock of standaloneLockFiles) {
      const manifest = path.join(path.dirname(lock), "Cargo.toml");
      if (!cargoOfflineFirst(["metadata", "--format-version", "1", "--manifest-path", manifest])) {
        die(`cargo metadata on ${path.relative(ROOT, manifest)} failed`);
      }
    }
    // xtask is its own workspace whose lockfile pins the root crates it uses by path, so
    // resolving it refreshes those entries and keeps CI's `cargo metadata --locked` passing
    if (fs.existsSync(xtaskManifest) && !cargoOfflineFirst(["metadata", "--format-version", "1", "--manifest-path", xtaskManifest])) {
      die("cargo metadata on xtask failed");
    }

    for (const dir of [MAIN, ...platformDirs()]) {
      const pkg = readJson(manifestPath(dir));
      pkg.version = version;
      if (pkg.optionalDependencies) {
        for (const name of Object.keys(pkg.optionalDependencies)) {
          pkg.optionalDependencies[name] = version;
        }
      }
      writeJson(manifestPath(dir), pkg);
    }

    const problems = versionProblems(version);
    if (problems.length) {
      die(`expected ${version} everywhere:\n  ${problems.join("\n  ")}`);
    }
    console.log(`warpspec crates and npm packages are all ${version}`);
  } catch (err) {
    restoreAll();
    const msg = err instanceof Error ? err.message : String(err);
    die(`${msg}; all files were restored`);
  }
}

/** Runs cargo offline when the registry cache allows it, else online; true on success */
function cargoOfflineFirst(/** @type {string[]} */ args) {
  const offline = spawnSync("cargo", [...args, "--offline"], { cwd: ROOT, stdio: "ignore" });
  if (offline.status === 0) return true;
  return spawnSync("cargo", args, { cwd: ROOT, stdio: ["ignore", "ignore", "inherit"] }).status === 0;
}

/** Copies the license files into a package */
function stageLicenses(/** @type {string} */ dir) {
  for (const f of LICENSES) fs.copyFileSync(path.join(ROOT, f), path.join(PACKAGES, dir, f));
}

/** Copies `from`'s binaries into `name`'s package, returning their checksums by binary */
function stage(/** @type {string | undefined} */ name, /** @type {string | undefined} */ from) {
  const { dir, exe } = target(name);
  if (!from) die("stage needs the directory holding warpspec");
  /** @type {Record<string, string>} */
  const sums = {};
  for (const bin of BINARIES) {
    const src = path.join(from, bin + exe);
    if (!fs.statSync(src, { throwIfNoEntry: false })?.isFile()) die(`no ${bin + exe} in ${from}`);
    const dest = path.join(PACKAGES, dir, bin + exe);
    fs.rmSync(dest, { force: true });
    fs.copyFileSync(src, dest);
    fs.chmodSync(dest, 0o755);
    sums[bin] = sha256(dest);
  }
  stageLicenses(dir);
  stageLicenses(MAIN);
  console.log(`staged ${name} into npm/packages/${dir}`);
  return sums;
}

/** The release target this machine runs, if any */
function hostTarget() {
  const key = `${process.platform}-${process.arch}`;
  return /** @type {Record<string, string>} */ ({
    "linux-x64": "x86_64-unknown-linux-gnu",
    "linux-arm64": "aarch64-unknown-linux-gnu",
    "darwin-arm64": "aarch64-apple-darwin",
    "darwin-x64": "x86_64-apple-darwin",
    "win32-x64": "x86_64-pc-windows-msvc",
  })[key];
}

/** @param {string} url */
async function download(url) {
  const res = await fetch(url, { redirect: "follow" });
  if (!res.ok) die(`GET ${url}: HTTP ${res.status}`);
  return Buffer.from(await res.arrayBuffer());
}

async function prepare(/** @type {string | undefined} */ tag) {
  if (!tag) die("prepare needs the release tag, such as v0.2.0");
  const version = parseVersion(tag);
  checkVersions(tag);
  const verified = process.env.WARPSPEC_VERIFIED_ARCHIVES;
  const archives = verified === undefined ? undefined : JSON.parse(verified);
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "warpspec-npm-"));
  try {
    const packages = [];
    for (const [name, { dir, archive: ext, exe }] of Object.entries(TARGETS)) {
      const base = `warpspec-${tag}-${name}`;
      const file = `${base}.${ext}`;
      // WARPSPEC_NPM_RELEASES points prepare at a local copy of the releases, for testing
      const releases = process.env.WARPSPEC_NPM_RELEASES || `https://github.com/${REPO}/releases/download`;
      const url = `${releases}/${tag}`;
      console.log(`downloading ${file}`);
      const archive = await download(`${url}/${file}`);
      const sums = (await download(`${url}/${base}.sha256`)).toString("utf8");
      const expected = sums
        .split("\n")
        .map((l) => l.trim().split(/\s+/))
        .find(([, f]) => f === file || f === `*${file}`)?.[0];
      const actual = createHash("sha256").update(archive).digest("hex");
      if (archives !== undefined && archives[file]?.sha256 !== actual) {
        die(`release record mismatch for ${file}`);
      }
      if (!expected || expected !== actual) {
        die(`checksum mismatch for ${file}: expected ${expected || "nothing"}, got ${actual}`);
      }
      const out = path.join(tmp, name);
      fs.mkdirSync(out);
      fs.writeFileSync(path.join(out, `archive.${ext}`), archive);
      if (ext === "zip") run("unzip", ["-q", "archive.zip"], { cwd: out });
      else run("tar", ["-xzf", "archive.tar.gz"], { cwd: out });
      for (const bin of BINARIES) checkFormat(path.join(out, bin + exe), name);
      const files = stage(name, out);
      packages.push({ target: name, dir, archive_sha256: actual, files });
    }

    // the host's binary must be the release it claims to be
    const host = hostTarget();
    if (host) {
      const bin = path.join(PACKAGES, target(host).dir, `warpspec${target(host).exe}`);
      const reported = output(bin, ["--version"]).trim();
      if (reported !== `warpspec ${version}`) die(`${bin} reports "${reported}", not warpspec ${version}`);
    }
    writeJson(PREPARED, { version, tag, packages });
    console.log(`prepared every package for ${tag}`);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

/**
 * Fails unless `file` is an executable for `name`: a manual run publishes without building,
 * so a mislabelled archive would otherwise reach users who can't run it
 * @param {string} file @param {string} name
 */
function checkFormat(file, name) {
  if (!fs.existsSync(file)) die(`the ${name} archive has no ${path.basename(file)}`);
  const want = target(name).format;
  const kind = executableFormat(fs.readFileSync(file));
  if (kind !== want) die(`${file} is ${kind || "not a known executable"}, not ${want} for ${name}`);
}

/** The OS and architecture an executable's header names, if it is one this release ships */
function executableFormat(/** @type {Buffer} */ head) {
  if (head.length < 64) return undefined;
  // ELF e_machine at 18 (little-endian): 62 x86-64, 183 aarch64
  if (head.readUInt32BE(0) === 0x7f454c46) {
    return /** @type {Record<number, string>} */ ({ 62: "linux-x86_64", 183: "linux-aarch64" })[head.readUInt16LE(18)];
  }
  // Mach-O 64-bit, cputype at 4: 0x0100000c arm64, 0x01000007 x86_64
  if (head.readUInt32LE(0) === 0xfeedfacf) {
    return /** @type {Record<number, string>} */ ({ 0x0100000c: "macos-arm64", 0x01000007: "macos-x86_64" })[
      head.readUInt32LE(4)
    ];
  }
  // PE: "MZ", the PE header's offset at 0x3c, then "PE\0\0" and the machine, 0x8664 for x64
  if (head.readUInt16LE(0) === 0x5a4d) {
    const pe = head.readUInt32LE(0x3c);
    if (pe + 6 > head.length || head.readUInt32LE(pe) !== 0x00004550) return undefined;
    return head.readUInt16LE(pe + 4) === 0x8664 ? "windows-x86_64" : undefined;
  }
  return undefined;
}

/** The staged files still match what prepare downloaded for this version */
function verifyPrepared(/** @type {string} */ version) {
  if (!fs.existsSync(PREPARED)) die("nothing is prepared; run prepare with the release tag first");
  const prepared = readJson(PREPARED);
  if (prepared.version !== version) die(`prepared ${prepared.version}, but the packages are ${version}`);
  for (const { dir, exe } of Object.values(TARGETS)) {
    const entry = prepared.packages.find((/** @type {{dir: string}} */ p) => p.dir === dir);
    if (!entry) die(`${dir} was not prepared`);
    for (const bin of BINARIES) {
      const file = path.join(PACKAGES, dir, bin + exe);
      if (!fs.existsSync(file) || sha256(file) !== entry.files[bin]) {
        die(`${file} is not the binary prepare staged; run prepare again`);
      }
    }
  }
  for (const dir of [MAIN, ...platformDirs()]) {
    for (const f of LICENSES) {
      if (!fs.existsSync(path.join(PACKAGES, dir, f))) die(`npm/packages/${dir} has no ${f}`);
    }
  }
}

/** Whether npm already has `name@version` */
function published(/** @type {string} */ name, /** @type {string} */ version) {
  const res = spawn("npm", ["view", `${name}@${version}`, "version"], { encoding: "utf8" });
  // a package without that version prints nothing; one never published is E404
  if (res.status === 0) return res.stdout.trim() !== "";
  if (/E404/.test(res.stderr)) return false;
  return die(`npm view ${name}@${version} failed: ${res.stderr.trim()}`);
}

function publish(/** @type {boolean} */ dryRun) {
  const version = readJson(manifestPath(MAIN)).version;
  checkVersions(version);
  verifyPrepared(version);
  // a prerelease such as 0.2.0-rc.1 goes to the "rc" dist-tag, never "latest"; npm refuses a
  // tag that parses as a version range, so a numeric one such as 0.2.0-1 (or "latest") goes to "next"
  const id = version.split("-")[1]?.split(".")[0];
  const pre = id && (/^[A-Za-z][0-9A-Za-z-]*$/.test(id) && id.toLowerCase() !== "latest" ? id : "next");
  const args = ["publish", "--access", "public", ...(pre ? ["--tag", pre] : []), ...(dryRun ? ["--dry-run"] : [])];

  // the main package last, so it never names a platform package npm lacks
  for (const dir of [...platformDirs(), MAIN]) {
    const name = readJson(manifestPath(dir)).name;
    // a rerun after a partial publish skips what is up already, since npm refuses a version twice
    if (!dryRun && published(name, version)) {
      console.log(`${name}@${version} is already on npm, skipping`);
      continue;
    }
    console.log(`publishing ${name}@${version}`);
    run("npm", args, { cwd: path.join(PACKAGES, dir) });
  }
}

/**
 * Packs the main package and the host's platform package, installs them as npm users would,
 * and checks the skill's example and a violating spec through npx, the shim and a global
 * install
 * @param {string[]} args
 */
function smoke(args) {
  const host = hostTarget();
  if (!host) die(`no release target for ${process.platform} ${process.arch}`);
  const { dir: platformDir, exe } = target(host);
  for (const f of BINARIES) {
    if (!fs.existsSync(path.join(PACKAGES, platformDir, f + exe))) {
      die(`npm/packages/${platformDir} has no ${f + exe}; stage it first`);
    }
  }
  const cacheAt = args.indexOf("--cache-dir");
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "warpspec-smoke-"));
  const cache = cacheAt >= 0 ? path.resolve(args[cacheAt + 1]) : path.join(tmp, "cache");

  try {
    const packs = path.join(tmp, "packs");
    fs.mkdirSync(packs);
    /** @param {string} dir */
    const pack = (dir) => {
      const out = JSON.parse(
        output("npm", ["pack", "--json", "--pack-destination", packs], { cwd: path.join(PACKAGES, dir) })
      )[0];
      const files = out.files.map((/** @type {{path: string}} */ f) => f.path);
      for (const f of LICENSES) {
        if (!files.includes(f)) die(`the ${out.name} tarball has no ${f}`);
      }
      return { file: path.join(packs, out.filename), files };
    };
    const main = pack(MAIN);
    const platform = pack(platformDir);
    for (const bin of BINARIES) {
      if (!platform.files.includes(bin + exe)) die(`the ${platformDir} tarball has no ${bin + exe}`);
    }

    const env = { ...process.env, WARPSPEC_NO_GPU: "1" };
    delete env.WARPSPEC_CACHE_DIR;
    // the JIT assertion below checks the default backend, not one the caller picked
    delete env.WARPSPEC_CPU_BACKEND;
    const install = ["--ignore-scripts", "--no-audit", "--no-fund", "--no-save"];

    const project = path.join(tmp, "project");
    fs.mkdirSync(project);
    writeJson(path.join(project, "package.json"), { private: true });
    run("npm", ["install", ...install, main.file, platform.file], { cwd: project, env });
    for (const f of ["skills/warpspec/examples/Lock.tla", "skills/warpspec/examples/Lock.cfg", "tests/specs/Jugs.tla", "tests/specs/Jugs.cfg"]) {
      fs.copyFileSync(path.join(ROOT, f), path.join(project, path.basename(f)));
    }

    const global = path.join(tmp, "global");
    run("npm", ["install", "--global", "--prefix", global, ...install, main.file, platform.file], { env });
    // npm puts a global command's .cmd shim in the prefix itself on Windows
    const globalBin = WINDOWS ? path.join(global, "warpspec.cmd") : path.join(global, "bin", "warpspec");

    /** @type {[string, string[]][]} */
    const launchers = [
      ["npx", ["npx", "--no-install", "warpspec"]],
      ["the shim", [process.execPath, path.join(project, "node_modules/warpspec/bin/warpspec")]],
      ["npm install -g", [globalBin]],
    ];
    for (const [how, [cmd, ...pre]] of launchers) {
      /** @param {string[]} a */
      const ws = (a) =>
        spawn(cmd, [...pre, ...a, "--cache-dir", cache], { cwd: project, env, encoding: "utf8" });

      // both CPU tiers run from the package without rustc; each is named, since a cache the
      // release step warmed sends the default to the compiled model
      for (const backend of ["interp", "jit"]) {
        const pick = ["--cpu-backend", backend];
        const lock = ws(["check", "Lock.tla", "--cpu", ...pick, "--json"]);
        const lockJson = parseReport(how, lock);
        if (
          lock.status !== 0 ||
          lockJson.result !== "ok" ||
          lockJson.stats.distinct !== 20 ||
          lockJson.stats.generated !== 49 ||
          lockJson.stats.depth !== 5 ||
          lockJson.cpu_backend !== backend
        ) {
          die(`${how}: Lock.tla on ${backend} gave exit ${lock.status}: ${lock.stdout}${lock.stderr}`);
        }
        const jugs = ws(["check", "Jugs.tla", "--cpu", ...pick, "--json"]);
        const jugsJson = parseReport(how, jugs);
        if (
          jugs.status !== 12 ||
          jugsJson.result !== "violation" ||
          jugsJson.violation.property !== "NotSolved" ||
          jugsJson.cpu_backend !== backend
        ) {
          die(`${how}: Jugs.tla on ${backend} gave exit ${jugs.status}: ${jugs.stdout}${jugs.stderr}`);
        }
        console.log(`${how}: Lock.tla ok on ${backend} (20 distinct, 49 generated, depth 5), Jugs.tla exit 12 NotSolved`);
      }
    }

    // without its platform package the shim must say what is missing and how to fix it
    const bare = path.join(tmp, "bare");
    fs.mkdirSync(bare);
    writeJson(path.join(bare, "package.json"), { private: true });
    run("npm", ["install", ...install, "--omit=optional", main.file], { cwd: bare, env });
    const missing = spawnSync(process.execPath, [path.join(bare, "node_modules/warpspec/bin/warpspec"), "--version"], {
      env,
      encoding: "utf8",
    });
    if (missing.status !== 1 || !missing.stderr.includes(`the ${platformPackage(platformDir)} package is not installed`)) {
      die(`a missing platform package gave exit ${missing.status}: ${missing.stderr}`);
    }
    console.log("a missing platform package exits 1 with an install hint");
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

/** @param {string} how @param {import("node:child_process").SpawnSyncReturns<string>} res */
function parseReport(how, res) {
  try {
    return JSON.parse(res.stdout.trim());
  } catch {
    return die(`${how}: stdout is not one JSON object (exit ${res.status ?? res.signal}):\n${res.stdout}${res.stderr}`);
  }
}

const [cmd, ...rest] = process.argv.slice(2);
try {
  switch (cmd) {
    case "version":
      setVersion(rest[0]);
      break;
    case "check-versions":
      checkVersions(rest[0]);
      break;
    case "stage":
      stage(rest[0], rest[1]);
      break;
    case "prepare":
      await prepare(rest[0]);
      break;
    case "smoke":
      smoke(rest);
      break;
    case "publish":
      publish(rest.includes("--dry-run"));
      break;
    default:
      die("usage: npm.mjs version|check-versions|stage|prepare|smoke|publish (see the header)");
  }
} catch (err) {
  if (err instanceof FatalError) {
    console.error(`npm.mjs: ${err.message}`);
    process.exit(1);
  }
  throw err;
}
