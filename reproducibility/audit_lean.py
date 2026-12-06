
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import hashlib,re,os,shutil,subprocess,sys
root=Path(__file__).resolve().parents[1]
stage=Path(sys.argv[1]).resolve()
stage.mkdir(exist_ok=True)
files=[*root.glob('formalizacion/*.lean'),*root.glob('optimizacion/*.lean'),*root.glob('question8/*.lean'),root/'RobustNorinSunArithmetic.lean']
for p in files: shutil.copyfile(p,stage/p.name)
raw=Path(sys.argv[2]).read_bytes()
assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()=='419f5b74281ac79fb83ab0063f51bce7f39541af'
up=raw.decode()
assert up.count('(h_trans : Transitive r)')==1
(stage/'Erdos134.lean').write_text(up.replace('(h_trans : Transitive r)','(h_trans : ∀ ⦃a b c⦄, r a b → r b c → r a c)'),encoding='utf-8')
source={p.stem:stage/p.name for p in files}
source['Erdos134']=stage/'Erdos134.lean'
deps={m:set(re.findall(r'^import\s+([\w.]+)',p.read_text(encoding='utf-8-sig'),re.M))&source.keys() for m,p in source.items()}
cache=Path(sys.argv[3])
env={**os.environ,'ELAN_TOOLCHAIN':'leanprover/lean4:v4.35.0-rc3','LEAN_PATH':os.pathsep.join([str(stage),*(str(p/'.lake/build/lib/lean') for p in cache.iterdir() if p.is_dir())])}
allowed={'propext','Classical.choice','Quot.sound'}
def run(m):
    for attempt in range(3):
        p=subprocess.run(['lean','-j','1','-o',m+'.olean',m+'.lean'],cwd=stage,env=env,capture_output=True,encoding='utf-8',errors='replace')
        output=p.stdout+p.stderr
        if p.returncode==0 or 'failed to read file' not in output: break
        print(f'Retrying cache read for {m}',flush=True)
    (stage/(m+'.audit.log')).write_text(output,encoding='utf-8')
    return p.returncode, output
reports={}
log=[]
def check(m,p):
    rc,out=p
    log.append(f'[{m}]\n{out}')
    if rc or 'sorryAx' in out or "uses 'sorry'" in out:
        raise SystemExit(f'FAIL {m}\n{out}')
    for key,values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]+)\]",out):
        assert {a.strip() for a in values.split(',')}<=allowed
        reports[key]=values
done=set()
pending=set(source)
running={}
with ThreadPoolExecutor(3) as workers:
    while pending or running:
        for m in sorted(pending,key=lambda m:(m!='Erdos134',m)):
            if len(running)==3: break
            if deps[m]<=done:
                running[workers.submit(run,m)]=m
                pending.remove(m)
        if not running: raise SystemExit(f'Unresolved targets: {pending}')
        for job in wait(running,return_when=FIRST_COMPLETED)[0]:
            m=running.pop(job); check(m,job.result()); done.add(m)
            print(f'PASS {len(done)}/{len(source)} {m}',flush=True)
keys=['RobustNorinSun.exists_cut_robust_min','RobustNorinSun.exists_cut_weighted','RobustNorinSun.exists_cut_capped_dual','RobustNorinSun.exists_cut_capped_primal_support','RobustNorinSun.capped_primal_eq_dual','FiniteLP.covering_packing_duality','RobustNorinSun.tripartite_constant_lower','RobustNorinSun.matching_linear_excess','RobustNorinSun.block_scale_limits','RobustNorinSun.question8_coefficient_one']
(stage/'ReleaseAudit.lean').write_text('import CappedPrimalDual\nimport AsymptoticBlocks\nimport ExtremalMatching\nimport ExtremalTripartite\nimport WeightedRobust\nimport Question8\n'+'\n'.join('#print axioms '+x for x in keys)+'\n',encoding='utf-8')
check('ReleaseAudit',run('ReleaseAudit'))
assert set(keys)<=reports.keys()
version=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
summary=f'PASS: {len(source)} source modules including the pinned upstream source; {len(reports)} declarations audited.'
(root/'audit'/'LEAN-BUILD.txt').write_text(version+'\n'+summary+'\n\n'+'\n'.join(log),encoding='utf-8')
(root/'audit'/'LEAN-SOURCES.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(root).as_posix()+'\n' for p in sorted(files)),encoding='utf-8')
print(summary)
