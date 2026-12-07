// Checks the shim delivers each interrupt to warpspec exactly once, since warpspec reads a
// second Ctrl-C as "abort now" instead of "save the checkpoint and exit 3"
//
// Run with: node --test npm/packages/warpspec/test/signals.test.js

"use strict";

const assert = require("node:assert/strict");
const { spawn } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { test } = require("node:test");

const SHIM = path.join(__dirname, "..", "bin", "warpspec");

// stands in for the native binary: counts SIGINTs and, like warpspec --checkpoint, exits 3 a
// second after the first one
const FAKE = `#!/usr/bin/env node
const fs = require("fs");
const out = process.env.FAKE_OUT;
let count = 0;
process.on("SIGINT", () => {
  count += 1;
  if (count === 1) {
    setTimeout(() => {
      fs.writeFileSync(out, String(count));
      process.exit(3);
    }, 1000);
  }
});
fs.writeFileSync(out + ".ready", String(process.pid));
setInterval(() => {}, 1000);
`;

/** The platform package the shim looks for, as its packageName picks it on glibc */
function platformPackage() {
  const { platform, arch } = process;
  if (platform === "darwin") return `@warpspec/darwin-${arch}`;
  return `@warpspec/linux-${arch}-gnu`;
}

/** A copy of the shim beside a node_modules holding the fake binary */
function fakeInstall() {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "warpspec-signals-"));
  const bin = path.join(root, "warpspec", "bin");
  fs.mkdirSync(bin, { recursive: true });
  fs.copyFileSync(SHIM, path.join(bin, "warpspec"));
  const pkg = path.join(root, "node_modules", platformPackage());
  fs.mkdirSync(pkg, { recursive: true });
  fs.writeFileSync(path.join(pkg, "package.json"), JSON.stringify({ name: platformPackage() }));
  fs.writeFileSync(path.join(pkg, "warpspec"), FAKE, { mode: 0o755 });
  // a preload that hides process.execve, to exercise the fallback wrapper
  const noExecve = path.join(root, "no-execve.js");
  fs.writeFileSync(noExecve, "delete process.execve;\n");
  return { root, shim: path.join(bin, "warpspec"), noExecve };
}

/** @param {string} file @param {number} ms */
async function waitFor(file, ms) {
  const deadline = Date.now() + ms;
  while (!fs.existsSync(file)) {
    if (Date.now() > deadline) throw new Error(`timed out waiting for ${file}`);
    await new Promise((resolve) => setTimeout(resolve, 20));
  }
}

/**
 * Runs the shim in a process group of its own, interrupts it once and returns how many SIGINTs
 * the fake binary saw and the shim's exit code
 *
 * @param {{ group: boolean, wrapper?: boolean }} opts
 */
async function interrupt({ group, wrapper = false }) {
  const { root, shim, noExecve } = fakeInstall();
  const out = path.join(root, "count");
  try {
    const nodeArgs = wrapper ? ["--require", noExecve, shim] : [shim];
    // detached makes the shim a group leader, so -pid signals the shim and the binary together
    // the way a terminal's Ctrl-C does
    const proc = spawn(process.execPath, [...nodeArgs, "check", "--checkpoint"], {
      detached: true,
      stdio: "ignore",
      env: { ...process.env, FAKE_OUT: out },
    });
    const exited = new Promise((resolve) => proc.on("exit", (code) => resolve(code)));
    await waitFor(`${out}.ready`, 10_000);
    process.kill(group ? -proc.pid : proc.pid, "SIGINT");
    const timeout = setTimeout(() => process.kill(-proc.pid, "SIGKILL"), 10_000);
    const code = await exited;
    clearTimeout(timeout);
    return { count: Number(fs.readFileSync(out, "utf8")), code };
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
}

const posix = process.platform !== "win32";
// @ts-ignore: process.execve is newer than the bundled typings
const execve = typeof process.execve === "function";

test("a process-group SIGINT reaches warpspec once", { skip: !posix || !execve }, async () => {
  assert.deepEqual(await interrupt({ group: true }), { count: 1, code: 3 });
});

test("a SIGINT sent to the shim alone reaches warpspec once", { skip: !posix }, async () => {
  assert.deepEqual(await interrupt({ group: false }), { count: 1, code: 3 });
});

test("the wrapper without execve passes on a SIGINT sent to it alone", { skip: !posix }, async () => {
  assert.deepEqual(await interrupt({ group: false, wrapper: true }), { count: 1, code: 3 });
});
