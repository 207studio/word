import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createContext, runInContext } from "node:vm";

const html = readFileSync(new URL("index.html", import.meta.url), "utf8");
const bytes = readFileSync(new URL("word_ui_web.wasm", import.meta.url));
const fills = [];
const canvas = {
  fill() { fills.push(this.fillStyle); },
  setTransform() {}, fillRect() {}, beginPath() {}, moveTo() {}, arc() {}, arcTo() {},
  lineTo() {}, stroke() {}, closePath() {}, fillText() {}
};
const elements = {};
const document = {
  documentElement: { classList: { contains: () => false } },
  createElement: () => ({ setAttribute(name, value) { this[name] = value; } }),
  getElementById: id => elements[id] ??= {
    style: {}, children: [], appendChild(child) { this.children.push(child); }, getContext: () => canvas,
    addEventListener(name, fn) { this[name] = fn; },
    getBoundingClientRect() { return { left: 0, top: 0, width: this.width / 2, height: this.height / 2 }; }
  }
};
const window = { addEventListener(name, fn) { this[name] = fn; } };
const context = createContext({ atob, document, window, getComputedStyle: () => ({ getPropertyValue: () => "" }) });
const evaluate = code => runInContext(code, context);
await evaluate(html.match(/<script>([\s\S]*?)<\/script>/)[1]);
assert.deepEqual(Buffer.from(evaluate("WORD_UI_WASM_B64"), "base64"), bytes);
assert.equal(elements.mainVal.textContent, "42");
assert.equal(elements.platformBtns.children.length, 6);
assert.deepEqual(fills.slice(-7), ["#0f172aff", "#1e1e1eff", "#3333ffff", ...Array(4).fill("#444444ff")]);
elements.uiCanvas.click({ clientX: 136, clientY: 114 });
assert.equal(evaluate("state.selectedCard"), 1);
assert.equal(evaluate("hitCard(804, 228)"), -1);
assert.equal(evaluate("hitCard(272, 316)"), -1);
assert.equal(evaluate("hitCard(272, state.h)"), -1);
assert.throws(() => evaluate("renderScene(319, 240, 1)"), /viewport/);
const presets = {
  macOS: [1, 28, 0], iOS: [6, 59, 34], Windows: [2, 0, 0],
  Linux: [3, 0, 0], Android: [5, 28, 24], Web: [4, 0, 0]
};
for (const button of elements.platformBtns.children) {
  const [id, top, bottom] = presets[button.textContent];
  button.onclick();
  assert.equal(button["aria-pressed"], "true");
  assert.equal(evaluate("state.platform"), id);
  assert.equal(evaluate("commands[6].y + commands[6].h <= state.h"), true);
  elements.wSlider.input({ target: { value: "920" } });
  elements.hSlider.input({ target: { value: "720" } });
  const commands = evaluate("commands");
  assert.equal(commands.length, 7);
  assert.equal(commands[0].y, top);
  assert.equal(commands[0].h, 720 - top - bottom);
  assert.deepEqual(Array.from(commands, r => r.radius), [0, 12, 10, 8, 8, 8, 8]);
  assert.equal(commands[6].w, 632);
  assert.equal(evaluate(`hitCard(272, ${400 + top})`), 3);
  window.keydown({ key: "k", metaKey: true, preventDefault() {} });
  assert.match(elements.shortcutStatus.textContent, id === 1 || id === 6 ? /MATCHED/ : /Other/);
}
console.log("Embedded WASM, canvas fills, card hits and six platform presets passed");
