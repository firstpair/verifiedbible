"""Validate each registered declaration and its dependencies before exporting."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
os.environ["PATH"] += os.pathsep + str(Path.home()/".elan/bin")
ALLOWED={'propext','Classical.choice','Quot.sound'}
def run(args,**kw):
    return subprocess.run(args,check=True,text=True,**kw)

def register(source):
    text=source.read_text()
    namespace='Bible.'+source.stem
    assert f'namespace {namespace}' in text
    entries=[]
    for m in re.finditer(r'^/-! ([^|]+) \| ([^|]*) \| (.+?)\n(.+?) -/\ntheorem (\w+) (.*?)(?=\n\n|\Z)',text,re.S|re.M):
        refs,people,title,note,decl,body=m.groups()
        thm=namespace+'.'+decl
        statement=body.partition(':= by')[0].partition(':=\n')[0].strip()
        links=sorted(set('Talmud.'+module+'.'+name for module,name in
            re.findall(r'\b([A-Z]\w*)\.(\w+)',body) if 'import VerifiedTalmud.'+module+'\n' in text
            and name in re.findall(r'^theorem (\w+)',(dependency/'VerifiedTalmud'/(module+'.lean')).read_text(),re.M)))
        if source.stem=='Agreements':
            assert '↔' in statement and links,(thm,links)
        direct=[p for p in people.split() if re.search(r'Catalog\.(?:«'+re.escape(p)+'»|'+re.escape(p)+r'\b)',statement)]
        line=text.count('\n',0,m.start(5))+1
        entries.append(dict(theorem=thm,people=people.split(),refs=refs.split(),title=title,note=note,
            proof='theorem '+decl+' '+body,type=statement,direct=direct,links=links,
            url=f'https://github.com/firstpair/verifiedbible/blob/main/Bible/{source.name}#L{line}'))
    assert len(entries)==len(re.findall(r'^theorem ',text,re.M))>0,source
    return entries

def check(source):
    entries=register(source)
    audit=''.join('#print axioms '+entry['theorem']+'\n' for entry in entries)
    result=run(['lean','--stdin'],input=source.read_text()+'\n'+audit,stdout=subprocess.PIPE)
    if 'warning:' in result.stdout: print(result.stdout,file=sys.stderr)
    for entry in entries:
        match=re.search("'"+re.escape(entry['theorem'])+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",result.stdout)
        assert match,entry['theorem']
        axioms=(match.group(1) or '').split(', ') if match.group(1) else []
        assert set(axioms)<=ALLOWED,(entry['theorem'],axioms)
        entry['axioms']=axioms
    return entries

def verify():
    config=tomllib.loads(Path('lakefile.toml').read_text())
    pin=config['require'][0]['rev']
    head=subprocess.check_output(['git','-C',str(dependency),'rev-parse','HEAD'],text=True).strip() if (dependency/'.git').exists() else (dependency/'HEAD').read_text().strip()
    if pin!=head: sys.exit(f'Expected VerifiedTalmud {pin}, found {head}')
    modules=sorted(Path("Bible").glob('*.lean'))
    assert sorted(Path('Bible.lean').read_text().splitlines())==['import Bible.'+m.stem for m in modules]
    # Recompile the import closure from source in isolation, so older local
    # objects cannot satisfy a new source revision.
    build=ROOT/'.lake'/'audit'
    build.mkdir(parents=True,exist_ok=True)
    os.environ['LEAN_PATH']=str(build)
    compiled=set()
    def compile_imports(path):
        for name in re.findall(r'^import (VerifiedTalmud\.\w+)$',path.read_text(),re.M):
            if name in compiled: continue
            rel=Path(name.replace('.','/')+'.lean')
            dest=build/rel
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(dependency/rel,dest)
            compile_imports(dest)
            run(['lean','-o',str(rel.with_suffix('.olean')),str(rel)],cwd=build)
            compiled.add(name)
    for module in modules: compile_imports(module)
    entries=[row for module in modules for row in check(module)]
    assert len(set(e['theorem'] for e in entries))==len(entries)
    return entries

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--talmud',type=Path,default=Path('.lake/packages/VerifiedTalmud'))
    p.add_argument('--output',type=Path,default=Path('statements.json'))
    args=p.parse_args()
    dependency=args.talmud.resolve()
    try: rows=verify()
    except subprocess.CalledProcessError as e:
        if e.stdout: print(e.stdout,file=sys.stderr)
        raise
    args.output.write_text(json.dumps(rows,ensure_ascii=False,indent=2)+'\n')
    print(len(rows),'statements checked,',sum(bool(r['links']) for r in rows),'shared models')
