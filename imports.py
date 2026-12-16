"""Build only the source-verified import closure used in the Bible register."""
import hashlib, os, re, shutil, subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

def compile_sources(dependency, build, targets):
    dependency=Path(dependency).resolve()
    build=Path(build).resolve()
    build.mkdir(parents=True, exist_ok=True)
    os.environ['LEAN_PATH']=str(build)
    version=subprocess.check_output(['lean','--version'])
    pending={}
    def imports(path):
        names=re.findall(r'^import (VerifiedTalmud\.\w+)\s*$',path.read_text(),re.M)
        for name in names: add(name)
        return names
    def add(name):
        if name not in pending:
            src=dependency/(name.replace('.','/')+'.lean')
            pending[name]=imports(src)
    for name in targets: add(name)
    hashes={}
    def compile_one(name):
        rel=Path(name.replace('.','/')+'.lean')
        source=dependency/rel
        dest=build/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        obj=dest.with_suffix('.olean')
        stamp=dest.with_suffix('.sha256')
        h=hashlib.sha256(version+source.read_bytes())
        for dep in pending[name]: h.update(hashes[dep].encode())
        key=h.hexdigest()
        if not (obj.exists() and stamp.exists() and stamp.read_text()==key+' '+hashlib.sha256(obj.read_bytes()).hexdigest()):
            shutil.copyfile(source,dest)
            subprocess.run(['lean','-j1','-o',str(rel.with_suffix('.olean')),str(rel)],cwd=build,check=True)
            stamp.write_text(key+' '+hashlib.sha256(obj.read_bytes()).hexdigest())
        return name,key
    with ThreadPoolExecutor(max_workers=int(os.environ.get('LEAN_JOBS','4'))) as pool:
        while pending:
            batch=[k for k,v in pending.items() if all(dep in hashes for dep in v)]
            if not batch: raise ValueError('import cycle')
            for key,value in pool.map(compile_one,batch):
                hashes[key]=value
                if len(hashes)%200==0: print(len(hashes),'imports checked',flush=True)
            for k in batch: del pending[k]
    return len(hashes)
