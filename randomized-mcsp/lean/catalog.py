"""Build and cross-check the searchable catalogue of the published Lean theorems."""
import argparse
import collections
import json
from pathlib import Path
import re
import subprocess
import os

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
EXPECTED = (15, 258, 1176)
DECL = re.compile(r"^(?:@\[simp\] )?theorem (\S+)", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sources():
    groups = json.loads(Path("topics.json").read_text(encoding="utf-8"))
    by_module = [m for g in groups for m in g["modules"]]
    files = sorted(Path("MCSPAudit").glob("*.lean"))
    names = re.findall(r"^#print axioms (\S+)", Path("Axioms.lean").read_text(encoding="utf-8"), re.M)
    require(sorted(by_module) == sorted(f.stem for f in files), "Check topic partition")
    require(len(set(g["id"] for g in groups)) == len(groups), "Duplicate topic")
    require(len(set(names)) == len(names), "Duplicate theorem name")
    require((len(groups), len(files), len(names)) == EXPECTED, "Unexpected totals")
    rows = {}
    for f in files:
        src = f.read_text(encoding="utf-8")
        for decl in DECL.finditer(src):
            name = names[len(rows)] if len(rows) < len(names) else ""
            line = src.count("\n", 0, decl.start()) + 1
            require(name.endswith("." + decl[1]), f"Name mismatch at {f}:{line}")
            rows[name] = {"module": f.stem, "line": line}
    require(len(rows) == len(names), "Axiom commands and source declarations differ")
    return groups, rows


def check_axioms(report):
    _, rows = sources()
    for name in rows:
        matches = re.findall(
            "^'" + re.escape(name) +
            r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
            report, re.M)
        require(len(matches) == 1, "Missing or duplicate axiom report for " + name)
        require(not matches[0] or set(matches[0].split(", ")) <= ALLOWED, "Unexpected axiom for " + name)
    return len(rows)


def extract():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    proc = subprocess.run(["lake", "env", "lean", "Inventory.lean"], check=True,
                          env=env, capture_output=True, text=True, encoding="utf-8")
    require(not proc.stderr.strip(), proc.stderr)
    records = [json.loads(s) for s in proc.stdout.splitlines() if s.strip()]
    return records


def document(output, path, content, write):
    target = Path(path)
    output.add(target)
    data = content.rstrip() + "\n"
    if write:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data.encode("utf-8"))
    else:
        require(target.is_file() and target.read_text(encoding="utf-8") == data,
                f"Out-of-date file {path}. Review and run python catalog.py --write")


def module_map(groups):
    files = {m: Path("MCSPAudit", m + ".lean") for g in groups for m in g["modules"]}
    def imports(path):
        return re.findall(r"^import MCSPAudit\.(\w+)", path.read_text(encoding="utf-8"), re.M)
    def link(name):
        return f"[{name}]({files[name].as_posix()})"
    roots = imports(Path("MCSPAudit.lean"))
    seen = set()
    def walk(m):
        if m not in seen:
            seen.add(m)
            for dep in imports(files[m]):
                walk(dep)
    for root in roots:
        walk(root)
    require(seen == set(files), "Some modules are unreachable from the library root")
    doc = ["# Direct Lean imports", "", "[Guide](README.md) · [Theorem catalogue](topics/README.md)", "",
           "Start at [MCSPAudit.lean](MCSPAudit.lean). Follow each link to its source file. "
           "The table records direct project imports. Library imports from the Lean toolchain are omitted.", "",
           "**Root imports**  " + ", ".join(map(link, roots)), ""]
    for g in groups:
        doc += [f"## {g['id'][:2]} · {g['title']}", "", "| Module | Direct project imports |", "|---|---|"]
        for m in g["modules"]:
            deps = ", ".join(map(link, imports(files[m]))) or "None"
            doc.append(f"| {link(m)} | {deps} |")
        doc.append("")
    return "\n".join(doc)


def make(write=False):
    groups, rows = sources()
    records = extract()
    require([i["name"] for i in records] == list(rows), "Lean environment inventory differs")
    by_module = collections.defaultdict(list)
    for item in records:
        name = item["name"]
        info = rows[name]
        require("MCSPAudit."+info["module"] == item["module"], f"Wrong module for {name}")
        require(item["type"].strip() and "⋯" not in item["type"], f"Missing or truncated type for {name}")
        by_module[info["module"]].append(item)
    pages = set()
    document(pages,"modules.md",module_map(groups),write)
    index = ["# Theorem catalogue", "",
             "[Guide](../README.md) · [PDF](../guide.pdf) · [Machine-readable index](../theorems.tsv)", "",
             "The 15 topics partition the 258 modules. Each entry opens the corresponding Lean source. "
             "The topic pages give types printed by Lean, including the hypotheses. "
             "Section numbers refer to the [research draft](../../README.md). The plus sign marks extensions.", "",
             "| Topic | Draft | Modules | Theorems |",
             "|---|---|---:|---:|"]
    tsv = ["id\ttopic\tmodule\tline\tname"]
    latex = ["% Generated by catalog.py from the verified source map."]
    contents = []
    number = 0
    for g in groups:
        slug, title = g["id"], g["title"]
        modules = g["modules"]
        require(g["entry"] in modules, slug)
        count = sum(len(by_module[m]) for m in modules)
        sec = g["sections"]
        index.append(f"| [{slug[:2]} · {title}]({slug}.md) | {sec} | {len(modules)} | {count} |")
        contents.append(r"\topicline{%s}{%s}{%s}{%s}" % (slug[:2],title,len(modules),count))
        doc = [f"# {slug[:2]} · {title}", "",
               f"[Catalogue](README.md) · [Guide](../README.md) · [Start in {g['entry']}](../MCSPAudit/{g['entry']}.lean)", "",
               f"{len(modules)} modules · {count} theorems · Draft {sec}", "", g["summary"], "",
               "The types below are pretty-printed from the imported Lean environment. "
               "Open a source line for local notation, definitions and the proof.", "",
               " · ".join(f"[{m}](#{m.lower()})" for m in modules), ""]
        entries = []
        for m in modules:
            doc.extend([f"## {m}", "", f"[Module](../MCSPAudit/{m}.lean) · {len(by_module[m])} named theorems", ""])
            if not by_module[m]:
                doc.extend(["This module supplies definitions used in other modules.", ""])
            for row in by_module[m]:
                number += 1
                line = rows[row["name"]]["line"]
                name = row["name"]
                require(re.fullmatch(r"[A-Za-z0-9_.]+", name), "Escape name for TeX")
                label = f"{number:04d}"
                doc.extend([f"### {label} · [{name}](../MCSPAudit/{m}.lean#L{line})",
                            "", "```lean", row["type"], "```", ""])
                tsv.append(f"{label}\t{slug}\tMCSPAudit.{m}\t{line}\t{name}")
                entries.append(r"\entry{%s}{%s}{%s}{%s}" % (label, name.replace("_",r"\_"),m,line))
        document(pages, f"topics/{slug}.md", "\n".join(doc), write)
        parts = (len(entries)+65)//66
        for p in range(parts):
            start, end = p*count//parts, (p+1)*count//parts
            mid = (start+end+1)//2
            latex.append(r"\topicpage{%s}{%s}{%s}{%d}{%d}{%d}{%d}{%s}{%s}" %
                         (slug[:2], title, sec, len(modules), count, p+1, parts, g["summary"], slug))
            latex.extend([r"\begin{minipage}[t]{.494\linewidth}\raggedright", *entries[start:mid],
                          r"\end{minipage}\hfill\begin{minipage}[t]{.494\linewidth}\raggedright",
                          *entries[mid:end], r"\end{minipage}\par"])
    index += ["| **Total** | | **258** | **1176** |", "",
              "RRSubring and WSShared contain definitions and contribute zero named theorems. "
              "The count includes auxiliary lemmas and finite examples. It excludes compiler-generated declarations."]
    document(pages,"topics/README.md","\n".join(index),write)
    document(pages,"theorems.tsv","\n".join(tsv),write)
    document(pages,"catalogue.tex","\n".join(latex),write)
    document(pages,"contents.tex","\n".join(contents),write)
    print(f"{len(groups)} topics, {len(by_module)} modules, {number} named theorems")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate tracked files after a successful build")
    make(write=parser.parse_args().write)
