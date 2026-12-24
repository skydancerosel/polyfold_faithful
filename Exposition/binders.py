"""Ask Lean which variables the declarations named in a comparison use.

Usage: python3 Exposition/binders.py          (the book: writes Exposition/binders.json)
       python3 Exposition/binders.py memoir   (the memoir: writes GWMemoir/comparison/binders.json)

It needs the compiled library, and is to be run when rows or declarations change. For most declarations
excerpts.py finds the variables from the text alone; only the others are written down.
"""
import json, pathlib, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
PROJ = HERE.parent
sys.path[:0] = [str(HERE), str(PROJ / 'GWMemoir' / 'comparison')]
import excerpts

LEAN = '''open Lean
set_option maxHeartbeats 0
run_cmd do
  let e ← getEnv
  let priv : NameMap ConstantInfo := e.constants.map₁.fold
    (fun a k v => if isPrivateName k then a.insert (privateToUserName k) v else a) {}
  let mut out := #[]
  for s in (← IO.FS.readFile "DIR/names.txt").splitOn "\\n" do
    let some c := (e.find? s.toName).orElse fun _ => priv.find? s.toName
      | out := out.push s!"{s}\\t?"
    let mut t := c.type
    let mut l := #[]
    while t.isForall do
      l := l.push <| if t.bindingInfo!.isInstImplicit then "[]" else toString t.bindingName!.eraseMacroScopes
      t := t.bindingBody!
    out := out.push (s ++ "\\t" ++ " ".intercalate l.toList)
  IO.FS.writeFile "DIR/binders.txt" ("\\n".intercalate out.toList)
'''


def main(memoir):
    if memoir:
        import build as G
        B, out = G.B, G.HERE / 'binders.json'
        items = G.load()
    else:
        import build_comparison as B
        out = HERE / 'binders.json'
        items = B.load()
    B.resolve_decls(items)
    decls = {d['full']: d for it in items for d in it['_decls']}
    modules = sorted({B.lean_file(d['path'])[:-5].replace('/', '.') for d in decls.values()})
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        (tmp / 'names.txt').write_text('\n'.join(decls))
        (tmp / 'Binders.lean').write_text(''.join(f'import {m}\n' for m in modules) + LEAN.replace('DIR', str(tmp)))
        subprocess.run(['lake', 'env', 'lean', str(tmp / 'Binders.lean')], cwd=PROJ, check=True)
        rows = [r.split('\t') for r in (tmp / 'binders.txt').read_text().split('\n')]
    keep, unknown, failed = {}, [], []
    for name, binders in rows:
        file, line = PROJ / B.lean_file(decls[name]['path']), decls[name]['line']
        if binders == '?':
            unknown.append(name)
            continue
        try:
            if excerpts.excerpt(file, line) != excerpts.excerpt(file, line, binders.split()):
                keep[name] = binders.split()
        except LookupError as err:
            failed.append(str(err))
    out.write_text('{' + ',\n'.join(f'{json.dumps(k, ensure_ascii=False)}: {json.dumps(v, ensure_ascii=False)}'
                                    for k, v in sorted(keep.items())) + '}\n')
    print(len(rows), 'declarations,', len(keep), 'written,', len(unknown), 'not known to Lean,', len(failed), 'not matched')
    for x in (unknown + failed)[:25]:
        print('  ', x[-260:])


if __name__ == '__main__':
    main(sys.argv[1:] == ['memoir'])
