"""Validate each registered declaration and its dependencies before exporting."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import catalog
import itertools
import json
import os
from pathlib import Path
import re
from imports import compile_sources
import subprocess
import sys
import tomllib

ROOT=Path(__file__).resolve().parent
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
        assert len(refs.split()) == len(set(refs.split())), (thm, 'Repeated citation')
        statement=body.partition(':= by')[0].partition(':=\n')[0].strip()
        links=sorted(set('Talmud.'+module+'.'+name for module,name in
            re.findall(r'\b(?:Talmud\.)?([A-Z]\w*)\.(\w+)',body) if 'import VerifiedTalmud.'+module+'\n' in text
            and name in re.findall(r'^theorem (\w+)',(dependency/'VerifiedTalmud'/(module+'.lean')).read_text(),re.M)))
        if links or source.stem in {
            'PrayerInThePsalms','WordsInThePsalms','GardenAndFlood','BlessingsAndReturn',
            'WisdomAndGifts','IsaiahInDiscussion','WordsOfLament',
            'ApocalypseAgreements','SecondCorinthAgreements','FirstCorinthAgreements','RomansAgreements','ActsAgreements','JohnWitnessAgreements','LukeAgreements','MarkAgreements','MatthewAgreements','ProverbsInstructionAgreements','ProverbsSpeechAgreements','ProverbsJudgmentAgreements','IsaiahTalmudOne','IsaiahTalmudTwo','EzekielTalmudAgreements','JeremiahTalmudAgreements','JobTalmudAgreements','OneKingsAgreements','TwoKingsAgreements','OneSamuelAgreements','TwoSamuelAgreements','JudgesAgreements','GenesisBeginningsAgreements','GenesisPatriarchsAgreements','GenesisJosephAgreements','ExodusEgyptAgreements','ExodusLawAgreements','ExodusCovenantAgreements','ExodusSanctuaryAgreements','NazariteAgreements','WildernessAgreements','BalaamAgreements','RefugeAgreements','FestivalAgreements','RedemptionAgreements','PriestlyAgreements','AltarAndKinship','InspectionAgreements','InaugurationAgreements','OfferingAgreements','SongOfMosesAgreements','FirstFruitsAgreements','PledgeAgreements','WitnessAgreements','ReleaseAgreements','RainAndTitheAgreements','HorebAgreements','FinalPsalmAgreements','HallelAgreements','RainPsalmAgreements','DoveAgreements','SongPsalmAgreements','DawnAgreements','EarlyPsalmAgreements','HoseaAgreements','SongAgreements','LamentAgreements','AmosAgreements','ReturnAgreements','TempleAgreements','ChroniclesAgreements','ZechariahAgreements','CoastAgreements','ShoreAgreements','MicahAgreements','GateAndGiftAgreements','PreacherAgreements','KoheletAgreements','InquiryAgreements','MeasureAgreements','CampAgreements','BirthrightAgreements','PeaceAgreements','RestitutionAgreements','NeighbourAgreements','AtonementAgreements','JubileeAgreements','ErrorAgreements','SacredFood','Offerings','HolinessAgreements','ExodusJudgments','AdventAgreements','AlternativeAgreements','LeviticusChoices','VowAgreements','RoyalAgreements','GateAgreements','Agreements','Parallels','ReadingAgreements','ShipAgreements','ArkAgreements','CrossingAgreements','FloodAndSign','JordanAgreements','LakesideAgreement','SpringAgreements','MarineAgreements','StormAgreements','EasternAgreements','NileAgreements','BrookAgreements','EstherAgreements','FurnaceAgreements','DanielAgreements','WellAgreements','JamesAgreements','JohnAgreements','PsalmAgreements','IsaiahAgreements','EzekielAgreements','BasinAgreements','JobAgreements','NumAgreements','LevAgreements','JoshuaAgreements','SirachAgreements','ExodusAgreements','DeuAgreements','TorahAgreements','KingdomAgreements','WaterReadings'}:
            assert '↔' in statement and links,(thm,links)
        line=text.count('\n',0,m.start(5))+1
        entries.append(dict(theorem=thm,people=people.split(),refs=refs.split(),title=title,note=note,
            proof='theorem '+decl+' '+body,type=statement,direct=[],links=links,
            url=f'https://github.com/firstpair/verifiedbible/blob/main/Bible/{source.name}#L{line}'))
    assert len(entries)==len(re.findall(r'^theorem ',text,re.M))>0,source
    return entries

def direct_check(entries):
    """Read the constants of the compiled proposition, separately from its proof."""
    return """
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let report (name : Name) : Elab.Command.CommandElabM Unit := do
    let some (.thmInfo thm) := env.find? name | throwError "Unknown theorem {name}"
    let mut keys := #[]
    for (k, _) in Bible.Register.catalogUses env thm.type do
      let .str _ id := k | throwError "Invalid key {k}"
      keys := keys.push id
    IO.println ("direct:" ++ name.toString ++ ":" ++ String.intercalate "," keys.toList)
""" + ''.join("  report ``" + entry['theorem'] + '\n' for entry in entries)

def attach_direct(entries, output):
    records = re.findall(r'^direct:([^:]+):([a-z0-9,-]*)$', output, re.M)
    assert len(records) == len(entries)
    for entry, (name, slugs) in zip(entries, records):
        assert entry['theorem'] == name
        keys = set(slugs.split(',')) if slugs else set()
        missing = keys - set(entry['people'])
        assert not missing, (name, 'Undocumented catalog constants', sorted(missing))
        entry['direct'] = [p for p in entry['people'] if p in keys]

def dependency_check(entries):
    # Check the proof term itself. Mentioning a theorem in a comment or
    # importing its module does not constitute a verified connection.
    lines = []
    for entry in entries:
        for link in entry['links']:
            lines.append(f"  requireUse ``{entry['theorem']} ``{link}")
    if not lines:
        return ''
    return """
open Lean in
run_cmd do
  let env ← getEnv
  let requireUse (decl dependency : Name) : Elab.Command.CommandElabM Unit := do
    let some (.thmInfo proof) := env.find? decl | throwError "Unknown theorem {decl}"
    unless proof.value.getUsedConstants.contains dependency do
      throwError "Missing proof dependency {decl} on {dependency}"
""" + '\n'.join(lines) + '\n'

def truth_tables(entries):
    """Evaluate the two propositions of a proved equivalence at every Boolean input."""
    calls=[]
    for entry in entries:
        signature=entry['type']
        params=re.match(r'^\(([\w ]+) : Bool\)\s*:\s*',signature)
        if not params or signature.count('↔')!=1 or any(c in signature for c in '∀∃'):
            continue
        names=params.group(1).split()
        if not 1 <= len(names) <= 4:
            continue
        entry['inputs']=names
        for values in itertools.product(('false','true'),repeat=len(names)):
            calls.append('evaluateBoth ('+entry['theorem']+' '+' '.join(values)+')')
    if not calls:
        return ''
    # Type inference reconstructs both sides from the theorem application.
    # The Decidable instances compute their values independently of the proof.
    return """
private def evaluateBoth {a b : Prop} [Decidable a] [Decidable b] (_ : a ↔ b) : String :=
  (if decide a then "1" else "0") ++ (if decide b then "1" else "0")
#eval IO.println ("truthRows:" ++ String.intercalate "," [
""" + ',\n'.join(calls) + '])\n'

def attach_tables(entries,output):
    rows=re.findall('^truthRows:([01,]+)$',output,re.M)
    if not any('inputs' in e for e in entries):
        assert not rows
        return
    assert len(rows)==1
    pairs=iter(rows[0].split(','))
    for entry in entries:
        if 'inputs' in entry:
            values=[next(pairs) for _ in range(2**len(entry['inputs']))]
            assert all(v in ('00','11') for v in values),entry['theorem']
            entry['truthRows'] = values
    assert next(pairs,None) is None

def check(source, compiled=False):
    entries=register(source)
    # Audit the same compiled constants later used by the verse register.
    if not compiled:
        obj = ROOT / '.lake/audit' / source.with_suffix('.olean')
        run(['lean', '-j2', '-o', str(obj), str(source)], stdout=subprocess.PIPE)
    audit=''.join('#print axioms '+entry['theorem']+'\n' for entry in entries)
    dependencies=dependency_check(entries)
    # Register.Keys already imports Command and FoldConsts for both checks.
    # Loading the full compiler for each module can exhaust open files.
    code=f'import Register.Keys\nimport Bible.{source.stem}\n'
    if source.stem == "JubileeCycle":
        code += """
#eval IO.println ("harvests:" ++ String.intercalate "," ((List.range 50).map
  (fun n => toString (Bible.JubileeCycle.remaining n))))
"""
    if source.stem == "NeighbourAgreements":
        code += """
#eval IO.println ("awards:" ++ String.intercalate "," ((List.range 9).map
  (fun i => toString (Talmud.DistinguishingMarksAndWitnesses.awardTo (i/3) (i%3)))))
"""
    if source.stem == "RestitutionAgreements":
        code += """
#eval IO.println ("fifths:" ++ String.intercalate "," ((List.range 20).map fun i =>
  let value := 5 * (i+1)
  let extra := Talmud.ChangeAcquiresAndTheFathersRobbery.addsFifth
  toString (extra true value) ++ "/" ++ toString (extra false value)))
"""
    if source.stem == "Birthright":
        code += """
#eval IO.println ("shares:" ++ String.intercalate "," ((List.range 7).map fun i =>
  let sons := i + 2
  let row := fun (extra : Bool) =>
    let unit := 2520 / (sons + if extra then 1 else 0)
    let pair := Bible.Birthright.portions (sons-1) unit extra
    toString pair.1 ++ "/" ++ toString unit ++ "/" ++ toString pair.2
  row false ++ "," ++ row true))
"""
    if source.stem == "MeasureAgreements":
        code += """
#eval IO.println ("allowances:" ++ String.intercalate "," ((List.range 10).map fun i =>
  let amount := 20 * (i+1)
  let extra := Talmud.TiltingTheScaleAHandbreadth.extra
  toString amount ++ "/" ++ toString (extra true amount) ++ "/" ++ toString (extra false amount)))
"""
    if source.stem == "Ruth":
        code += """
#eval IO.println ("family:" ++ String.intercalate "," Bible.Ruth.line)
"""
    if source.stem == "GateAndGiftAgreements":
        code += """
#eval IO.println ("quorum:" ++ String.intercalate "," ((List.range 13).map fun n =>
  toString (Talmud.BlessingEldersQuorum.need n)))
#eval IO.println ("ship:" ++ String.intercalate "," ([false,true].map fun b =>
  toString (Talmud.WhatIsSoldWithAShip.soldItems 4 3 b)))
"""
    result=run(['lean','-j2','--stdin'],input=code+'\n'+audit+dependencies+direct_check(entries)+truth_tables(entries),stdout=subprocess.PIPE)
    attach_direct(entries,result.stdout)
    attach_tables(entries,result.stdout)
    if source.stem == "Ruth":
        [family] = re.findall(r'^family:([a-z,]+)$',result.stdout,re.M)
        [lineage] = [e for e in entries if e["theorem"] == "Bible.Ruth.lineage"]
        assert family.split(',') == lineage["people"]
        lineage["lineage"] = family.split(',')
    if source.stem == "GateAndGiftAgreements":
        for key,name,expected in [('quorum','elders',[max(10-n,0) for n in range(13)]),
                                  ('ship','anchors',[4,7])]:
            [values] = re.findall('^'+key+r':([0-9,]+)$',result.stdout,re.M)
            [item] = [e for e in entries if e["theorem"] == "Bible.GateAndGiftAgreements."+name]
            item[key] = [int(v) for v in values.split(',')]
            assert item[key] == expected
    if source.stem == "MeasureAgreements":
        [values] = re.findall(r'^allowances:([0-9/,]+)$',result.stdout,re.M)
        rows = [[int(n) for n in row.split('/')] for row in values.split(',')]
        assert rows == [[20*n,2*n,n] for n in range(1,11)]
        [item] = [e for e in entries if e["theorem"] == "Bible.MeasureAgreements.allowances"]
        item["allowances"] = rows
    if source.stem == "Birthright":
        [values] = re.findall(r'^shares:([0-9/,]+)$',result.stdout,re.M)
        shares = [[int(n) for n in row.split('/')] for row in values.split(',')]
        assert len(shares) == 14
        for i,(first,unit,rest) in enumerate(shares):
            assert first + rest == 2520 and first == (1+i%2)*unit and rest == (1+i//2)*unit
        [division] = [e for e in entries if e["theorem"] == "Bible.Birthright.division"]
        division["shares"] = shares
    if source.stem == "RestitutionAgreements":
        [values] = re.findall(r'^fifths:([0-9/,]+)$',result.stdout,re.M)
        amounts = [[int(n) for n in pair.split('/')] for pair in values.split(',')]
        assert amounts == [[n,0] for n in range(1,21)]
        [supplement] = [e for e in entries if e["theorem"] == "Bible.RestitutionAgreements.supplement"]
        supplement["fifths"] = amounts
    if source.stem == "NeighbourAgreements":
        [values] = re.findall(r'^awards:([012,]+)$',result.stdout,re.M)
        awards = [int(n) for n in values.split(',')]
        assert awards == [0,0,2,0,0,2,1,1,0]
        [evidence] = [e for e in entries if e["theorem"] == "Bible.NeighbourAgreements.evidence"]
        evidence["witnessAwards"] = awards
    if source.stem == "JubileeCycle":
        [values] = re.findall(r'^harvests:([0-9,]+)$',result.stdout,re.M)
        remaining = [int(n) for n in values.split(',')]
        assert remaining == [sum(y % 7 != 0 for y in range(n+1,50)) for n in range(50)]
        [step] = [e for e in entries if e["theorem"] == "Bible.JubileeCycle.step"]
        step["remainingHarvests"] = remaining
    if re.search(r'(^|\s)warning:', result.stdout): print(result.stdout,file=sys.stderr)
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
    targets = {name for module in modules for name in
        re.findall(r'^import (VerifiedTalmud\.\w+)$',module.read_text(),re.M)}
    compile_sources(dependency,ROOT/'.lake/audit',sorted(targets))
    keys,shared=catalog.directory()
    src=Path('Bible/Catalog.lean')
    assert src.read_text()==catalog.render(keys,shared)
    # Rebuild every locally imported module before checking its dependents.
    imports = {m.stem: set(re.findall(r'^import Bible\.(\w+)$',m.read_text(),re.M))
               for m in modules}
    needed = {'Catalog'}.union(*imports.values())
    assert needed <= imports.keys(), needed - imports.keys()
    out = ROOT/'.lake/audit/Bible'
    out.mkdir(exist_ok=True)
    keys_obj = out.parent / 'Register/Keys.olean'
    keys_obj.parent.mkdir(exist_ok=True)
    run(['lean', '-j2', '-DwarningAsError=true', '-o', str(keys_obj), 'Register/Keys.lean'])
    for name in TopologicalSorter(imports).static_order():
        if name in needed:
            run(['lean','-j2','-o',str(out/(name+'.olean')),f'Bible/{name}.lean'])
    # The reader consumes the same verse groups and terms used by Markets.lean.
    market = json.loads(Path('market.json').read_text())
    entries = ',\n'.join('  (' + ', '.join(json.dumps(x) for x in row) + ')' for row in market)
    source = Path('Bible/Markets.lean').read_text()
    assert source.split('def entries : List (String × String × List String) := [\n',1)[1].split('\n]',1)[0] == entries
    stations = json.loads(Path('stations.json').read_text())
    assert set(stations) == {'en','it','la','ru','he'}
    route = Path('Bible/Itinerary.lean').read_text().split('def route : List (String × Nat) := [\n')[1].split(']')[0]
    for lang, rows in stations.items():
        assert [v for _,v,_ in rows] == [3,*range(5,38),*range(41,49)]
        assert all(keys[key]=='place' and term for key,_,term in rows)
        assert route == ',\n'.join(f'  ("{key}", {v})' for key,v,_ in rows), lang
    border = json.loads(Path('border.json').read_text())
    assert set(border) == set(stations)
    source = Path('Bible/JoshuaBorders.lean').read_text()
    for lang, rows in border.items():
        assert len(rows)==16
        for part,name,ch in [(rows[:8],'judah',15),(rows[8:],'benjamin',18)]:
            assert all(keys[k]==('person' if k=='bohan' else 'place') and c==ch and term for k,c,v,term in part)
            # Russian and Hebrew place the ascent and stone in 18:17.
            def douay(key,verse):
                if lang in ('ru','he') and ch==18 and key in ('adummim','bohan'):
                    assert verse==17
                    return 18
                return verse
            fields = ',\n'.join(f'  ("{k}", {douay(k,v)})' for k,c,v,term in part)
            start = f'def {name} : List (String × Nat) := [\n'
            assert source.split(start,1)[1].split(']',1)[0] == fields,lang
    pairs=json.loads(Path('bethlehem.json').read_text())
    assert list(pairs)==['en','it','la','ru','he']
    assert all(len(pair)==2 for pair in pairs.values())
    positions=',\n'.join('  ['+','.join(str(n) for n,_ in row)+']' for pair in pairs.values() for row in pair)
    source=Path('Bible/Bethlehem.lean').read_text()
    assert source.split('def readings : List (List Nat) := [\n')[1].split(']\n\n',1)[0]==positions
    periods=json.loads(Path('periods.json').read_text())
    assert [r[0] for r in periods]==['en','it','la','ru']
    expected=',\n'.join('  ('+','.join(json.dumps(x) for x in r[:4])+')' for r in periods)
    gate=Path('Bible/Gates.lean').read_text()
    assert gate.split('def periods : List (String × String × Nat × Nat) := [\n')[1].split(']',1)[0]==expected
    parallels=json.loads(Path('amos.json').read_text())
    assert set(parallels)=={'en','it','la','ru','he'}
    prophet=Path('Bible/PropheticWaters.lean').read_text()
    for lang,(a,b,n) in parallels.items():
        for label,words in [('First',a),('Last',b)]:
            assert f'def {lang}{label} : List String := '+json.dumps(words,ensure_ascii=False,separators=(',',':')) in prophet.splitlines()
        assert f'matched {lang}First {lang}Last {n}' in prophet
        assert 0<n<min(len(a),len(b)) and a[-n:]==b[-n:] and a[-n-1]!=b[-n-1]
    sirach = json.loads(Path('sirach.json').read_text())
    assert set(sirach)=={'en','it','la','ru'}
    source=Path('Bible/SirachWaters.lean').read_text()
    for lang, rows in sirach.items():
        assert all(keys[key]=='place' and term for key,_,term in rows)
        fields=',\n'.join(f'  ("{key}", {v}, "{term}")' for key,v,term in rows)
        start=f'def {lang} : List (String × Nat × String) := [\n'
        assert source.split(start,1)[1].split('\n]',1)[0]==fields,lang
    # The city register preserves both the directory identity and the
    # printed form at each of the 12 portions and 12 gate inscriptions.
    tribes = json.loads(Path('tribes.json').read_text())
    source = Path('Bible/EzekielCity.lean').read_text()
    assert set(tribes) == {'en','it','la','ru','he'}
    positions = [*range(1,8), *range(23,28), *[31+i//3 for i in range(12)]]
    for lang, rows in tribes.items():
        assert [v for _,v,_ in rows] == positions
        assert all(keys[key]=='people' and word for key,_,word in rows)
        fields = ',\n'.join('  (' + ', '.join(json.dumps(x,ensure_ascii=False) for x in row) + ')' for row in rows)
        start = f'def {lang} : List (String × Nat × String) := [\n'
        assert source.split(start,1)[1].split('\n]',1)[0] == fields, lang
    # The lists presented to readers must be the lists checked in Lean.
    for file, module, languages in [
        ('recipients','RomanLetters',{'en','it','la','ru'}),
        ('isaiah','IsaiahIslands',{'en','it','la','ru','he'}),
    ]:
        recipients = json.loads(Path(file+'.json').read_text())
        assert set(recipients) == languages
        source = Path('Bible',module+'.lean').read_text()
        for lang, rows in recipients.items():
            unnamed = (lang == 'ru') if file == 'recipients' else lang in {'en','it','la'}
            for i,(key,word) in enumerate(rows):
                assert word and (key == '' if unnamed and i == 0 else key in keys)
            fields = ',\n'.join('  (' + ', '.join(json.dumps(x,ensure_ascii=False) for x in row) + ')' for row in rows)
            start = f'def {lang} : List (String × String) := [\n'
            assert source.split(start,1)[1].split('\n]',1)[0] == fields,lang
    modules.remove(src)
    entries=[]
    # Consume results in source order so parallel checking preserves the register.
    with ThreadPoolExecutor(max_workers=int(os.environ.get('BIBLE_JOBS','1'))) as pool:
        for i,rows in enumerate(pool.map(check, modules, (m.stem in needed for m in modules)),1):
            if i == 1 or i % 10 == 0 or i == len(modules):
                print(f'Checked argument module {i}/{len(modules)}: {modules[i-1].stem}',flush=True)
            entries.extend(rows)
    for row in entries:
        missing = set(row['people']) - keys.keys()
        assert not missing, (row['theorem'], sorted(missing))
    # In this directory jacob is the father of Joseph in Matthew.
    for row in entries:
        for book, wrong in [('Jol.', 'joel'), ('Zep.', 'zephaniah'), ('Nam.', 'nahum'), ('Oba.', 'obadiah'), ('Hag.', 'joshua')]:
            if any(ref.startswith(book) for ref in row['refs']):
                assert wrong not in row['people'],row['theorem']
        if any(ref.startswith('Mic.') for ref in row['refs']):
            assert not {'micah','jacob'}.intersection(row['people']),row['theorem']
        if all(ref.startswith(('1Jn.', '2Jn.', '3Jn.')) for ref in row['refs']):
            assert 'john' not in row['people'],row['theorem']  # John the Baptist
        if 'Rev.2.20' in row['refs'] and all(r.startswith('Rev.') for r in row['refs']):
            assert 'jezebel' not in row['people'],row['theorem']
        if 'jacob' in row['people']:
            assert any(ref.startswith('Mat.1.') for ref in row['refs']),row['theorem']
    print(len(keys),'catalog keys checked,',len(shared),'shared with Talmud')
    assert len(set(e['theorem'] for e in entries))==len(entries)
    import register as address_index
    address_index.index(entries)
    return entries

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--talmud',type=Path,default=Path('.lake/packages/VerifiedTalmud'))
    p.add_argument('--output',type=Path,default=Path('statements.json'))
    args=p.parse_args()
    os.chdir(ROOT)
    dependency=args.talmud.resolve()
    try: rows=verify()
    except subprocess.CalledProcessError as e:
        if e.stdout: print(e.stdout,file=sys.stderr)
        raise
    args.output.write_text(json.dumps(rows,ensure_ascii=False,indent=2)+'\n')
    print(len(rows),'statements checked,',sum(bool(r['links']) for r in rows),'shared models')
