"""Ask Lean for the binders of every declaration named in the comparison, and write binders.json.

Usage: python3 GWMemoir/comparison/binders.py   (needs the compiled library; run it when rows are added)
"""
import json, pathlib, subprocess, tempfile
import build as G

LEAN = '''open Lean
set_option maxHeartbeats 0
run_cmd do
  let mut out := ""
  let e ← getEnv
  for s in (← IO.FS.readFile "DIR/names.txt").splitOn "\\n" do
    let some c := (e.find? s.toName).orElse fun _ => e.constants.map₁.fold
      (fun a k v => if a.isNone && privateToUserName k == s.toName then some v else a) none
      | throwError "no declaration {s}"
    let mut t := c.type
    let mut l := []
    while t.isForall do
      l := l ++ [if t.bindingInfo!.isInstImplicit then "[]" else toString t.bindingName!.eraseMacroScopes]
      t := t.bindingBody!
    out := out ++ s ++ "\\t" ++ " ".intercalate l ++ "\\n"
  IO.FS.writeFile "DIR/binders.txt" out
'''

if __name__ == '__main__':
    items = G.load()
    G.B.resolve_decls(items)
    decls = {d['full']: G.B.lean_file(d['path'])[:-5].replace('/', '.') for it in items for d in it['_decls']}
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        (tmp / 'names.txt').write_text('\n'.join(decls))
        (tmp / 'Binders.lean').write_text(''.join(f'import {m}\n' for m in sorted(set(decls.values())))
                                          + LEAN.replace('DIR', str(tmp)))
        subprocess.run(['lake', 'env', 'lean', str(tmp / 'Binders.lean')], cwd=G.PROJ, check=True)
        rows = [r.split('\t') for r in (tmp / 'binders.txt').read_text().splitlines()]
    (G.HERE / 'binders.json').write_text(json.dumps({n: b.split() for n, b in rows}, ensure_ascii=False, indent=0) + '\n')
    print(len(rows), 'declarations')
