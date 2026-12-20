"""Check the questions, passages, subjects and readings of all maritime episodes.

Run after concordance.py and variants.py. Only --site needs the reader
and Node. No network connection or remote repository is used.
"""
import argparse
import json
import os
import re
import subprocess
from pathlib import Path

from canon import ROOT
from register import OUT, compile_lean
from variants import MANIFEST as VARIANTS, attach
from versions import LANGS, digest, independent

FOLDER = ROOT / 'Maritime'
MANIFEST = FOLDER / 'manifest.json'
EDITIONS = ['en', *LANGS]
MODULES = ['Maritime/Index', 'Maritime/Questions', 'Maritime/Parallels', 'Maritime']


def questions():
    entries = {}
    for pos,row in enumerate((FOLDER/'Questions.lean').read_text().splitlines(),1):
        if not row.startswith('  ⟨⟨.«'):
            continue
        pattern = r'  ⟨⟨.«(\w+)», (\d+), (\d+)⟩, (\d+), (\d+), \x60\x60(Bible\.\w+\.\w+)⟩[,\]]'
        b,c,start,stop,v,theorem = re.fullmatch(pattern,row).groups()
        key = f'{b}.{c}.{start}'
        assert key not in entries and int(start) <= int(v) <= int(stop)
        entries[key] = dict(verse=f'{b}.{c}.{v}',theorem=theorem,line=pos)
    assert len(entries) == len({x['theorem'] for x in entries.values()}) == 90
    return entries


def site_records(site, selected):
    # Read the checked local proofs before sources.json is written.
    local,positions = attach()
    direct = json.loads(VARIANTS.read_text())['direct']
    entries = {lang:{} for lang in LANGS}
    for (lang,r),name in positions.items():
        entries[lang][r] = dict(reading=name)
    for name,model in local.items():
        model['direct'] = direct[name]
    extra = independent()
    other = {info['theorem']:direct[info['theorem']] for info in extra.values()}
    sources = dict(maritime=dict(questions=selected),versions=dict(readings=extra),
                   variants=dict(entries=entries,readings=local,independent=other))
    run = ['node',site.parent/'scripts/maritime.mjs',ROOT/'statements.json']
    return json.loads(subprocess.check_output(run,input=json.dumps(sources),text=True))


def unique(raw):
    fields = raw.split()
    assert len(fields) == len(set(fields))
    return fields


def decode(output, selected):
    records = {}
    for row in output.splitlines():
        kind,anchor,lang,*values = row.split('\t')
        if kind == 'Q':
            verse,model = values
            assert anchor not in records and selected[anchor]['verse'] == verse
            assert selected[anchor]['theorem'] == model
            records[anchor] = dict(title=lang,editions={})
        elif kind == 'P':
            addresses,focused = values
            editions = records[anchor]['editions']
            assert lang in EDITIONS and lang not in editions
            rows = [dict(ref=r,subjects={}) for r in unique(addresses)]
            editions[lang] = dict(selected=unique(focused),rows=rows)
        elif kind in ('V','K'):
            r,a,b = values
            [line] = [x for x in records[anchor]['editions'][lang]['rows'] if x['ref']==r]
            if kind == 'V':
                assert 'models' not in line
                line.update(models=sorted(unique(a)),quotes=sorted(unique(b)))
            else:
                assert a not in line['subjects']
                line['subjects'][a] = sorted(unique(b))
        else:
            raise ValueError(row[:120])
    return records


def inventory(records, selected):
    assert list(records) == list(selected)
    assert len(set(v['title'] for v in records.values())) == len(records)
    totals,hashes = {},{}
    for lang in EDITIONS:
        cells = []
        refs,names,proofs,quotes = set(),set(),set(),set()
        focus_count = verses = subjects = direct = models = excerpts = 0
        for a,episode in records.items():
            if lang not in episode['editions']:
                continue
            passage = episode['editions'][lang]
            chosen = passage['selected']
            rows = []
            for line in passage['rows']:
                r = line['ref']
                assert line['models'], (lang,a,r)
                if r in chosen:
                    assert selected[a]['theorem'] in line['models'], (lang,a,r)
                links = []
                for key,hits in sorted(line['subjects'].items()):
                    assert hits and set(hits) <= set(line['models']), (lang,a,r,key)
                    links.append([key,hits])
                    names.add(key)
                    subjects += 1
                    direct += len(hits)
                rows.append([r,line['models'],line['quotes'],links])
                refs.add(r)
                proofs.update(line['models'])
                quotes.update(line['quotes'])
                verses += 1
                models += len(line['models'])
                excerpts += len(line['quotes'])
            addresses = [row[0] for row in rows]
            # The reader opens a continuous range, so test every verse in it.
            b,c,v = addresses[0].split('.')
            assert addresses == [f'{b}.{c}.{int(v)+i}' for i in range(len(rows))]
            assert chosen and chosen == [r for r in addresses if r in chosen]
            if lang == 'en':
                assert chosen == [selected[a]['verse']] and a == addresses[0]
            cells.append([a,episode['title'],chosen,rows])
            focus_count += len(chosen)
        totals[lang] = dict(episodes=len(cells),verses=len(refs),verseLinks=verses,
                            selected=focus_count,subjects=len(names),subjectLinks=subjects,
                            directLinks=direct,models=len(proofs),modelLinks=models,
                            quotations=len(quotes),quotationLinks=excerpts)
        hashes[lang] = digest(cells)
    return dict(counts=totals,questions=selected,linksSHA256=hashes)


def check_axioms():
    decls = []
    for path in MODULES:
        parts = []
        for line in Path(path+'.lean').read_text().splitlines():
            if line.startswith('namespace '):
                parts.append(line.split()[1])
            elif line.startswith('end '):
                assert parts.pop() == line.split()[1]
            elif line.startswith('theorem '):
                decls.append('.'.join([*parts,line.split()[1]]))
        assert not parts
    assert len(decls) == len(set(decls)) and 'Bible.Maritime.excerpt_reading' in decls
    script = 'import Maritime\n'+''.join(f'#print axioms {d}\n' for d in decls)
    result = subprocess.check_output(['lean','--stdin'],input=script,text=True)
    for name in decls:
        match = re.search("'" + re.escape(name) +
                          r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",result)
        assert match and set(re.split(r',\s*',match[1] or '')) <= {
            '', 'propext', 'Classical.choice', 'Quot.sound'}, name
    return len(decls)


def verify(site=None,generate=False):
    print('Checked',check_axioms(),'maritime proofs',flush=True)
    selected = questions()
    proc = subprocess.run(['lean','-DwarningAsError=true','--run','MaritimeAudit.lean'],
                          stdout=subprocess.PIPE,text=True)
    if proc.returncode:
        raise RuntimeError('Maritime audit failed\n'+proc.stdout[-2000:])
    records = decode(proc.stdout,selected)
    info = inventory(records,selected)
    if site:
        projected = site_records(site,selected)
        for a,record in records.items():
            assert record == projected[a], a
        assert inventory(projected,selected) == info
    expected = json.dumps(info,indent=2)+'\n'
    if generate:
        MANIFEST.write_text(expected)
    assert MANIFEST.read_text() == expected
    print('Checked maritime indexes',info['counts'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--site',type=Path)
    parser.add_argument('--generate',action='store_true')
    parser.add_argument('--compare-only',action='store_true')
    args = parser.parse_args()
    if args.compare_only and args.generate:
        parser.error('comparison cannot write files')
    if (args.compare_only or args.generate) and not args.site:
        parser.error('specify --site to generate or compare')
    site = args.site.resolve() if args.site else None
    os.chdir(ROOT)
    os.environ['LEAN_PATH'] = str(OUT)
    os.environ['PATH'] += os.pathsep + str(Path.home()/'.elan/bin')
    if args.compare_only:
        selected = questions()
        snapshot = inventory(site_records(site,selected),selected)
        assert json.loads(MANIFEST.read_text()) == snapshot
        print(json.dumps(snapshot))
        return
    for module in MODULES:
        compile_lean(module)
    verify(site,args.generate)


if __name__ == '__main__':
    main()
