import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../", import.meta.url));
const tmp = mkdtempSync(join(tmpdir(), "word-ui-"));
const check = process.argv.includes("--check");

function publish(name, bytes) {
  const path = join(root, "web-shell", name);
  if (existsSync(path) && readFileSync(path).equals(bytes)) return;
  if (check) throw Error(`Stale ${name}`);
  const staged = join(tmp, name);
  writeFileSync(staged, bytes);
  renameSync(staged, path);
}

try {
  const out = join(tmp, "dashboard.wasm");
  execFileSync(process.env.WORDC || "wordc", ["ws", "build", root, "--crate=word-ui-draw",
    "--target=wasm32", "--release", "--no-cache", "-o", out], { stdio: "inherit" });
  const bytes = readFileSync(out);
  const html = readFileSync(join(root, "web-shell/index.html"), "utf8");
  const pattern = /const WORD_UI_WASM_B64 = "[^"]*";/g;
  if (html.match(pattern)?.length !== 1) throw Error("Expected one embedded WASM asset");
  publish("word_ui_web.wasm", bytes);
  publish("index.html", Buffer.from(html.replace(pattern, `const WORD_UI_WASM_B64 = "${bytes.toString("base64")}";`)));
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
