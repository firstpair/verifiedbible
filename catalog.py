"""Build the stable key directory. Use the explicit identity map for shared people."""
import json,re
from pathlib import Path

ROOT=Path(__file__).resolve().parent
GROUPS={'People':'person','Peoples':'people','Places':'place','Spellings':'spelling','Other':'other'}

def render(entries,links):
    lines=['import VerifiedTalmud.CatalogAdditions','',
       '/-! Directory identifiers for Bible.yachts. Shared identifications are editorial.',
       'Unshared people use a separate slug prefix. A spelling is a lexical entry. -/',
       'namespace Bible.Catalog','',
       'inductive Kind where','  | people | place | spelling | other','  deriving DecidableEq, Repr','',
       'structure Entry where','  kind : Kind','  slug : String','  deriving DecidableEq, Repr','']
    assert set(links)<=entries.keys() and len(links)==len(set(links.values()))
    for slug,kind in sorted(entries.items()):
        assert re.fullmatch('[a-z0-9-]+',slug)
        if slug in links:
            assert kind=='person'
            rhs=f'Talmud.Person := Talmud.Catalog.«{links[slug]}»'
        elif kind=='person':
            rhs=f'Talmud.Person := ⟨"bible/{slug}"⟩'
        else:
            rhs=f'Entry := ⟨.{kind}, "{slug}"⟩'
        lines.append(f'def «{slug}» : {rhs}')
    lines+=['','end Bible.Catalog','']
    return '\n'.join(lines)

def directory():
    return json.loads((ROOT/'directory.json').read_text()),json.loads((ROOT/'identities.json').read_text())

if __name__=='__main__':
    import sys
    if len(sys.argv)>1:
        names=json.loads(Path(sys.argv[1]).read_text())
        index={p['id']:GROUPS[p['group']] for p in names}
        assert len(index)==len(names)
        (ROOT/'directory.json').write_text(json.dumps(index,sort_keys=True,indent=2)+'\n')
    (ROOT/'Bible/Catalog.lean').write_text(render(*directory()))
