import struct
from copy import deepcopy
from dataclasses import dataclass, field


class Invalid(ValueError):
    pass


def check(ok, label, detail):
    if not ok:
        raise Invalid(f"{label}: {detail}")


def unpack(data, pos, fmt):
    check(pos >= 0 and pos + struct.calcsize("<" + fmt) <= len(data), "truncated field", pos)
    return struct.unpack_from("<" + fmt, data, pos)


def string(data, pos):
    return data[pos:data.index(0, pos)].decode()


@dataclass
class Image:
    format: str
    kind: str
    start: int
    end: int
    entry: int | None = None
    imports: set = field(default_factory=set)
    exports: dict = field(default_factory=dict)
    symbols: dict = field(default_factory=dict)
    calls: dict = field(default_factory=dict)
    addresses: dict = field(default_factory=dict)
    common_sites: set = field(default_factory=set)
    bodies: dict = field(default_factory=dict)
    code_section: tuple | None = None
    virtual: int | None = None


def arm_calls(data, image, stubs=None):
    for pc in range(image.start, image.end - 3, 4):
        insn, = unpack(data, pc, "I")
        if insn >> 26 == 0x25 and pc not in image.calls:
            dest = pc + (((insn & 0x3ffffff) ^ 0x2000000) - 0x2000000) * 4
            image.calls[pc] = (stubs or {}).get(dest, dest)
        if insn & 0x1f000000 == 0x10000000 and pc not in image.addresses and pc not in image.common_sites:
            immediate = ((insn >> 5 & 0x7ffff) << 2) | (insn >> 29 & 3)
            delta = (immediate ^ 0x100000) - 0x100000
            if insn >> 31:
                add, = unpack(data, pc + 4, "I")
                if add & 0xffc00000 == 0x91000000:
                    image.addresses[pc] = (pc & ~4095) + delta * 4096 + (add >> 10 & 4095)
            elif delta:
                image.addresses[pc] = pc + delta
    return image


def x64_calls(data, image, iat=None, data_bias=0):
    for pc in range(image.start, image.end - 4):
        if data[pc] == 0xe8:
            dest = pc + 5 + unpack(data, pc + 1, "i")[0]
            if image.start <= dest < image.end and pc not in image.calls:
                image.calls[pc] = dest
        if data[pc] == 0x8d and data[pc + 1] & 0xc7 == 5 and pc + 6 <= image.end:
            dest = pc + 6 + unpack(data, pc + 2, "i")[0]
            image.addresses.setdefault(pc + 2, dest - data_bias)
        if iat and data[pc:pc + 2] == b"\xff\x15":
            slot = pc + 6 + unpack(data, pc + 2, "i")[0]
            check(slot in iat, "missing IAT slot", slot)
            image.calls[pc] = iat[slot]
    return image


def elf(data, arm):
    check(data[:6] == b"\x7fELF\x02\x01", "ELF64", data[:6])
    kind, machine, _, entry, ph, sh = unpack(data, 16, "HHIQQQ")
    check(machine == (183 if arm else 62), "ELF machine", machine)
    phsize, phnum, shsize, shnum, names = unpack(data, 54, "5H")
    if kind == 1:
        sections = [unpack(data, sh + i * shsize, "IIQQQQIIQQ") for i in range(shnum)]
        strings = sections[names][4]
        text = next(i for i, s in enumerate(sections) if string(data, strings + s[0]) == ".text")
        pos, size = sections[text][4:6]
        image = Image("elf", "object", pos, pos + size)
        image.virtual = sum(s[5] for s in sections if s[1] == 8)
        symbols = []
        for _, ty, _, _, offset, length, link, _, _, step in sections:
            if ty == 2:
                for i in range(offset, offset + length, step):
                    key, info, _, index, value = unpack(data, i, "IBBHQ")
                    name = string(data, sections[link][4] + key)
                    symbols.append((name, index))
                    if name and index == 0:
                        image.imports.add(name)
                    if index == text and info & 15 == 2:
                        image.symbols[name] = pos + value
                        if info >> 4:
                            image.exports[name] = pos + value
        for _, ty, _, _, offset, length, _, section, _, step in sections:
            if ty == 4 and section == text:
                for i in range(offset, offset + length, step):
                    at, info = unpack(data, i, "QQ")
                    if info & 0xffffffff in (2, 4) and data[pos + at - 1] == 0xe8:
                        image.calls[pos + at - 1] = symbols[info >> 32][0]
                    elif info & 0xffffffff == 2:
                        _, index = symbols[info >> 32]
                        image.addresses[pos + at] = sections[index][4] + 4 + unpack(data, i + 16, "q")[0]
    else:
        check(kind in (2, 3), "ELF type", kind)
        segments = [unpack(data, ph + i * phsize, "II6Q") for i in range(phnum)]
        _, _, offset, va, _, size, _, _ = next(s for s in segments if s[0] == 1 and s[1] & 1)
        pc = offset + entry - va
        image = Image("elf", "executable", pc, offset + size, pc)
        image.virtual = sum(s[6] - s[5] for s in segments if s[0] == 1)
    return arm_calls(data, image) if arm else x64_calls(data, image)


def macho(data):
    magic, cpu, _, kind, count = unpack(data, 0, "5I")
    check((magic, cpu) == (0xfeedfacf, 0x100000c) and kind in (1, 2), "Mach-O arm64", magic)
    sections = {}
    symtab = indirect = entry = None
    pos = 32
    for _ in range(count):
        cmd, size = unpack(data, pos, "II")
        if cmd == 0x19:
            for i in range(unpack(data, pos + 64, "I")[0]):
                item = pos + 72 + i * 80
                sections[string(data, item)] = unpack(data, item + 32, "QQ8I")
        elif cmd == 2:
            symtab = unpack(data, pos + 8, "III")
        elif cmd == 0xb:
            indirect, = unpack(data, pos + 56, "I")
        elif cmd == 0x80000028:
            entry, = unpack(data, pos + 8, "Q")
        pos += size
    addr, size, start, _, rel, count, *_ = sections["__text"]
    image = Image("macho", "object" if kind == 1 else "executable", start, start + size, entry)
    image.virtual = sum(s[1] for s in sections.values() if s[6] & 255 == 1)
    sympos, nsym, strings = symtab
    names, values = [], []
    common = None
    for i in range(nsym):
        idx, info, section, desc, value = unpack(data, sympos + 16 * i, "IBBHQ")
        name = string(data, strings + idx).removeprefix("_")
        names.append(name)
        values.append(value)
        if kind == 1 and info == 1 and value:
            check(common is None and name == "word$stdio" and section == 0 and desc == 3 << 8
                  and value == 2 * (32768 + 24), "invalid common symbol", name)
            common = i
            image.virtual += value
        elif info & 0xf == 1:
            image.imports.add(name)
        elif section and info & 0xe == 0xe and addr <= value < addr + size:
            image.symbols[name] = start + value - addr
            if info & 1:
                image.exports[name] = image.symbols[name]
    pages, offsets = {}, {}
    for i in range(count):
        offset, info = unpack(data, rel + 8 * i, "II")
        if info >> 28 == 2 and info & (1 << 27):
            image.calls[start + offset] = names[info & 0xffffff]
        if info >> 28 == 3:
            check(info >> 24 == 0x3d and offset + 4 not in pages, "invalid PAGE21", offset)
            pages[offset + 4] = info & 0xffffff
            if pages[offset + 4] == common:
                check(unpack(data, start + offset, "II") == (0x90000000, 0x91000000),
                      "invalid common reference", offset)
                image.common_sites.add(start + offset)
                continue
            va, _, file, *_ = sections["__const"]
            image.addresses[start + offset] = file + values[info & 0xffffff] - va
        if info >> 28 == 4:
            check(info >> 24 == 0x4c and offset not in offsets, "invalid PAGEOFF12", offset)
            offsets[offset] = info & 0xffffff
    check(pages == offsets, "mismatched Mach-O PAGE21/PAGEOFF12", (pages, offsets))
    check((common is not None) == bool(image.common_sites), "unreferenced common symbol", common)
    stubs = {}
    if "__stubs" in sections:
        va, length, _, _, _, _, _, first, step, _ = sections["__stubs"]
        for i in range(length // step):
            index, = unpack(data, indirect + (first + i) * 4, "I")
            stubs[start + va - addr + i * step] = names[index]
    return arm_calls(data, image, stubs)


def pe(data):
    header, = unpack(data, 60, "I")
    magic, cpu, count, size, version = unpack(data, header, "4sHH12xH2xH")
    check((data[:2], magic, cpu, version) == (b"MZ", b"PE\0\0", 0x8664, 523), "PE32+", magic)
    optional = header + 24
    sections = {}
    for i in range(count):
        pos = optional + size + 40 * i
        sections[string(data, pos)] = unpack(data, pos + 8, "4I")

    def file_offset(rva):
        return next(off + rva - base for _, base, raw, off in sections.values() if base <= rva < base + raw)

    length, va, raw, start = sections[".text"]
    check(length <= raw, "PE text", length)
    image = Image("pe", "executable", start, start + length, file_offset(unpack(data, optional + 16, "I")[0]))
    image.virtual = sum(size for size, _, raw, _ in sections.values() if not raw)
    exports, = unpack(data, optional + 112, "I")
    if exports:
        count, addresses, names, ordinals = unpack(data, file_offset(exports) + 24, "4I")
        for i in range(count):
            index, = unpack(data, file_offset(ordinals) + 2 * i, "H")
            name, = unpack(data, file_offset(names) + 4 * i, "I")
            target, = unpack(data, file_offset(addresses) + 4 * index, "I")
            symbol = string(data, file_offset(name))
            image.exports[symbol] = image.symbols[symbol] = file_offset(target)
    rva, = unpack(data, optional + 120, "I")
    iat = {}
    if rva:
        pos = file_offset(rva)
        while True:
            lookup, _, _, dll, table = unpack(data, pos, "5I")
            if not table:
                break
            library = string(data, file_offset(dll))
            check(library.lower().endswith(".dll"), "PE DLL", dll)
            thunk = file_offset(lookup or table)
            while name := unpack(data, thunk, "Q")[0]:
                check(unpack(data, file_offset(table), "Q")[0] == name, "IAT mismatch", table)
                symbol = library + "!" + string(data, file_offset(name) + 2)
                iat[start + table - va] = symbol
                image.imports.add(symbol)
                thunk += 8
                table += 8
            pos += 20
    _, base, _, offset = sections[".rdata"]
    return x64_calls(data, image, iat, base - offset - (va - start))


def wasm(data):
    check(data[:8] == b"\0asm\1\0\0\0", "wasm header", data[:8])
    image = Image("wasm", "wasm_module", 0, 0, virtual=0)
    pos = 8

    def number(limit=5):
        nonlocal pos
        value = 0
        for i in range(limit):
            byte = data[pos]
            pos += 1
            value |= (byte & 127) << (7 * i)
            if byte < 128:
                return value
        raise Invalid("oversize wasm integer")

    def name():
        nonlocal pos
        size = number()
        pos += size
        return data[pos - size:pos].decode()

    indices, exports, calls = [], {}, {}
    functions = None
    while pos < len(data):
        header = pos
        section = number()
        size = number()
        end = pos + size
        check(end <= len(data), "wasm section", section)
        if section == 2:
            for _ in range(number()):
                name()
                indices.append(name())
                check(number() == 0, "non-function import", indices[-1])
                number()
            image.imports.update(indices)
        elif section == 3:
            functions = number()
            for _ in range(functions):
                number()
        elif section == 5:
            check(number() == 1, "wasm memory", pos)
            flags = number()
            image.virtual = number() * 65536
            if flags & 1:
                number()
        elif section == 7:
            for _ in range(number()):
                symbol, kind, index = name(), number(), number()
                exports[symbol] = index if kind == 0 else None
        elif section == 10:
            check(number() == functions, "function count", functions)
            image.start, image.end = pos, end
            image.code_section = ("code", header, end)
            for _ in range(functions):
                prefix = pos
                length = number()
                stop = pos + length
                image.bodies[prefix] = (pos, stop)
                indices.append(prefix)
                for _ in range(number()):
                    number()
                    number()
                while pos < stop:
                    at = pos
                    op = data[pos]
                    pos += 1
                    if op == 0x10:
                        calls[at] = number()
                    elif op in (2, 3, 4, 12, 13, 0x3f, 0x40, 0x41, 0x42) or 0x20 <= op <= 0x24:
                        number(10)
                    elif 0x28 <= op <= 0x3e:
                        number()
                        number()
                    elif op == 0x0e:
                        for _ in range(number() + 1):
                            number()
                    elif op == 0xfc:
                        sub = number()
                        check(sub in (10, 11), "wasm bulk operation", sub)
                        number()
                        if sub == 10:
                            number()
                    elif op in (0x43, 0x44):
                        pos += 4 if op == 0x43 else 8
                    else:
                        check(op in (0, 1, 5, 11, 15, 26, 27) or 0x45 <= op <= 0xc4, "wasm opcode", op)
                check(pos == stop and data[pos - 1] == 11, "wasm body", prefix)
        else:
            pos = end
        check(pos == end, "wasm length", section)
    image.exports = {key: indices[i] if i is not None else None for key, i in exports.items()}
    image.calls = {pc: indices[i] for pc, i in calls.items()}
    return image


def read(data, target):
    try:
        if target == "wasm32":
            image = wasm(data)
        elif target == "windows-x64":
            image = pe(data)
        elif target in ("macos-arm64", "ios-arm64"):
            image = macho(data)
        elif target == "baremetal-x64":
            image = x64_calls(data, Image("baremetal", "executable", 0, len(data), 0))
        else:
            image = elf(data, target.endswith("arm64"))
        check(0 <= image.start < image.end <= len(data), "code bounds", image)
        return image
    except (IndexError, KeyError, StopIteration, TypeError, ZeroDivisionError) as exc:
        raise Invalid(f"malformed {target} artifact") from exc


def ranges(rows, length, contiguous):
    end = 0
    for row in rows:
        start, stop = row["start"], row["end"]
        check(type(start) is int and type(stop) is int and end <= start < stop <= length
              and row["bytes"] == stop - start and row["name"], "invalid range", row)
        if contiguous:
            check(start == end, "gap before section", row)
        end = stop
    if contiguous:
        check(end == length, "file coverage", end)


def closure(graph, roots):
    pending, visited = list(roots), set()
    while pending:
        name = pending.pop()
        if name not in visited:
            visited.add(name)
            pending.extend(graph.get(name, ()))
    return visited


def validate_report(report, target, kind, length):
    check((report["target"], report["artifact_kind"], report["file_bytes"]) == (target, kind, length),
          "artifact identity", target)
    sections, spans = report["sections"], report["spans"]
    ranges(sections, length, True)
    ranges(spans, length, False)
    for role in ("external", "padding"):
        expected = sum(s["bytes"] for s in sections if s["kind"] == role)
        check(report[role + "_bytes"] == expected, role, expected)
    check(type(report["virtual_bytes"]) is int and report["virtual_bytes"] >= 0, "virtual size", target)
    check(report["dead_runtime_bytes"] == report["unattributed_word_bytes"] == 0, "dead or unmapped bytes", target)
    for field_name, role in (("functions", "function"), ("helpers", "helper"), ("startup", "startup"), ("data", "data")):
        check(report[field_name] == [s for s in spans if s["kind"] == role], "span index", field_name)
    owners = {s["name"]: s for s in spans}
    check(len(owners) == len(spans), "duplicate owner", target)
    runtime = sum(s["bytes"] for s in report["helpers"])
    check(report["runtime_bytes"] == runtime and report["dead_runtime_ratio"] == (0 if runtime else None),
          "runtime accounting", runtime)
    helpers = sorted(s["name"] for s in report["helpers"])
    check(helpers == report["planned"] == report["emitted"] == report["reachable"], "helper sets", helpers)
    roots, imports = set(report["roots"]), set(report["imports"])
    for section in sections:
        check(section["kind"] in ("metadata", "external", "data", "padding", "code"), "section kind", section)
        if section["kind"] == "data":
            covered = sum(s["bytes"] for s in report["data"]
                          if section["start"] <= s["start"] < s["end"] <= section["end"])
            check(covered == section["bytes"], "data coverage", section["name"])
    check(roots and all(owners[r]["kind"] in ("startup", "function") for r in roots), "invalid roots", roots)
    graph = {}
    for name, span in owners.items():
        check(span["section"] and name == span["owner"], "span owner", name)
        graph[name] = set()
        for edge in span["relocations"]:
            check(span["start"] <= edge["offset"] < span["end"], "relocation bounds", edge)
            check(edge["target"] in owners or edge["target"] in imports, "missing target", edge)
            graph[name].add(edge["target"])
    reached = closure(graph, roots)
    code = [s for s in spans if s["kind"] in ("startup", "helper", "function")]
    missing = (imports | {s["name"] for s in code}) - reached
    check(not missing, "unreachable", sorted(missing))
    for path in report["root_paths"]:
        check(path and path[0] in roots and len(set(path)) == len(path)
              and all(b in graph.get(a, ()) for a, b in zip(path, path[1:])), "root path", path)
    check({p[-1] for p in report["root_paths"]} == reached, "missing root path", target)
    return code


def validate(data, report, target, kind):
    image = read(data, target)
    check((report["format"], kind) == (image.format, image.kind), "file format", target)
    code = validate_report(report, target, kind, len(data))
    check(sorted(image.imports) == report["imports"], "import table", image.imports)
    check(sorted(image.exports) == report["exports"], "export table", image.exports)
    if image.virtual is not None:
        check(image.virtual == report["virtual_bytes"], "memory reservation", image.virtual)
    sections = [(s["name"], s["start"], s["end"]) for s in report["sections"] if s["kind"] == "code"]
    expected = image.code_section or ("__text" if image.format == "macho" else ".text", image.start, code[-1]["end"])
    check(sections == [expected], "code section", sections)
    by_start = {s["start"]: s for s in code}
    if image.bodies:
        check(len(code) == len(image.bodies), "wasm bodies", len(image.bodies))
        for prefix, (body, end) in image.bodies.items():
            span = by_start.get(body) or by_start.get(prefix)
            check(span and span["end"] == end, "wasm body bounds", prefix)
            by_start[prefix] = span
    else:
        end = image.start
        for span in code:
            check(span["start"] == end and span["end"] <= image.end, "code coverage", span["name"])
            end = span["end"]
        if image.format in ("elf", "baremetal") and kind == "executable":
            check(end == min((s["start"] for s in report["data"]), default=image.end), "payload coverage", end)
        else:
            check(end == image.end, "text coverage", end)
    for name, pos in image.symbols.items():
        if name in image.exports or name == "main":
            check(pos in by_start and by_start[pos]["name"] == name, "symbol offset", name)
    seeds = {offset for offset in image.exports.values() if offset is not None}
    if image.entry is not None:
        seeds.add(image.entry)
    if "main" in image.symbols:
        seeds.add(image.symbols["main"])
    check(all(offset in by_start for offset in seeds), "entry offsets", seeds)
    roots = {by_start[offset]["name"] for offset in seeds}
    check(roots <= set(report["roots"]), "missing file root", roots)
    graph = {s["name"]: set() for s in code}
    for pc, dest in image.calls.items():
        source = next((s for s in code if s["start"] <= pc < s["end"]), None)
        check(source is not None, "unowned call", pc)
        if isinstance(dest, int):
            check(dest in by_start, "missing call target", (pc, dest))
            dest = by_start[dest]["name"]
        offsets = {pc, pc + 1, pc + 2} if target.endswith("x64") else {pc}
        check(any(e["offset"] in offsets and e["target"] == dest for e in source["relocations"]),
              "call mismatch", (pc, dest))
        graph[source["name"]].add(dest)
    if image.format != "wasm":
        literals = {s["start"]: s["name"] for s in report["data"]}
        expected = {(at, literals[dest]) for at, dest in image.addresses.items() if dest in literals}
        actual = {(e["offset"], e["target"]) for span in code for e in span["relocations"]
                  if e["target"] in literals.values()}
        check(expected == actual and {name for _, name in actual} == set(literals.values()),
              "literal references", (expected, actual))
    missing = (image.imports | set(report["emitted"])) - closure(graph, roots)
    check(not missing, "unreachable in file", sorted(missing))
    if image.format == "macho" and kind == "executable":
        obj = report["object"]
        original = validate_report(obj, target, "object", obj["file_bytes"])
        check(obj["format"] == "macho" and obj["file_bytes"] > 0, "prelink object", target)
        check(sum(s["bytes"] for s in original) == image.end - image.start + report["linker_removed_bytes"],
              "linked code size", target)
    return image


def controls(data, report):
    failures = {}
    for case in ("omitted helper", "omitted import", "extra helper"):
        changed = deepcopy(report)
        spans = changed["spans"]
        helper = next(s for s in reversed(spans) if s["kind"] == "helper")
        if case == "extra helper":
            extra = "$extra"
            check(helper["bytes"] > 1 and all(e["offset"] < helper["end"] - 2 for e in helper["relocations"]), "control helper", helper)
            helper["end"] -= 1
            helper["bytes"] -= 1
            start = helper["end"]
            spans.insert(spans.index(helper) + 1, dict(helper, name=extra, owner=extra, start=start,
                                                       end=start + 1, bytes=1, relocations=[]))
            helper["relocations"].append({"offset": start - 1, "target": extra})
            expected = "wasm bodies"
        else:
            if case == "omitted helper":
                missing = helper["name"]
                spans.remove(helper)
                expected = "wasm bodies"
            else:
                missing = changed["imports"].pop()
                spans[:] = [s for s in spans if s["name"] != missing]
                expected = "import table"
            for span in spans:
                span["relocations"] = [e for e in span["relocations"] if e["target"] != missing]
        paths = {name: [name] for name in changed["roots"]}
        pending = list(paths)
        edges = {s["name"]: s["relocations"] for s in spans}
        while pending:
            name = pending.pop()
            for edge in edges.get(name, []):
                target = edge["target"]
                if target not in paths:
                    paths[target] = [*paths[name], target]
                    pending.append(target)
        changed["root_paths"] = list(paths.values())
        changed["functions"] = [s for s in spans if s["kind"] == "function"]
        changed["helpers"] = [s for s in spans if s["kind"] == "helper"]
        changed["runtime_bytes"] = sum(s["bytes"] for s in changed["helpers"])
        for field_name in ("planned", "emitted", "reachable"):
            changed[field_name] = sorted(s["name"] for s in changed["helpers"])
        try:
            validate(data, changed, "wasm32", "wasm_module")
        except Invalid as error:
            check(str(error).startswith(expected + ":"), "wrong control failure", error)
            failures[case] = str(error)
        else:
            raise Invalid(f"undetected mutation: {case}")
    return failures
