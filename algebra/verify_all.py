"""Clean project build. Run from the directory containing lakefile.toml."""
from pathlib import Path
import argparse, concurrent.futures as cf, graphlib, hashlib, os, re, shutil
import subprocess as sp, sys, tomllib
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def inspect(root):
    cfg=tomllib.loads((root/'lakefile.toml').read_text())
    target,=cfg['defaultTargets']
    files={p.stem:p for p in root.glob('*.lean')}
    assert set(files)=={x['name'] for x in cfg['lean_lib']}
    g={m:set(re.findall(r'^\s*import\s+([\w.]+)',p.read_text(),re.M))&files.keys() for m,p in files.items()}
    closure={target}
    for m in reversed(list(graphlib.TopologicalSorter(g).static_order())):
        if m in closure: closure.update(g[m])
    assert closure==files.keys(), 'incomplete entry point'
    for f in files.values():
        if f.with_suffix('.olean').exists():sys.exit('Use a clean extraction')
    if (root/'.lake/build').exists() or (root/'fresh-audit').exists():sys.exit('Use a clean extraction')
    return target,files,g,cfg['require']
if not __debug__:sys.exit('Run without -O')
parser=argparse.ArgumentParser()
parser.add_argument('--mathlib',type=Path,help='Use an existing pinned mathlib checkout with cached dependencies')
parser.add_argument('--also',type=Path,help='Check an identical subproject in the same fresh build')
parser.add_argument('-j',type=int,default=2,help='Number of compiler processes')
args=parser.parse_args()
root=Path.cwd()
target,files,g,deps=inspect(root)
targets={target:set(files)}
print('verify_all.py',sha(Path(__file__)), 'jobs',args.j,flush=True)
if args.also:
    t,f,h,d=inspect(args.also)
    assert d==deps and (args.also/'lean-toolchain').read_bytes()==Path('lean-toolchain').read_bytes()
    assert all(m in files and sha(files[m])==sha(p) and h[m]==g[m] for m,p in f.items())
    targets[t]=set(f)
    print('Identical subproject',t,len(f),'sources and imports verified',flush=True)
out=root/'fresh-audit'
out.mkdir(exist_ok=False)
env=dict(os.environ)
if args.mathlib:
    base=args.mathlib.resolve()
    assert (base/'lean-toolchain').read_text().strip()==Path('lean-toolchain').read_text().strip()
    if (base/'.git').exists():
        assert sp.check_output(['git','-C',base,'rev-parse','HEAD'],text=True).strip()==deps[0]['rev']
    paths=[p/'.lake/build/lib/lean' for p in [base,*sorted((base/'.lake/packages').iterdir())] if p.is_dir()]
    assert (paths[0]/'Mathlib').is_dir()
    assert not any((p/(m+'.olean')).exists() for p in paths for m in files)
    libs=os.pathsep.join(map(str,paths))
    lean=shutil.which('lean')
    print('Preinstalled mathlib dependencies. Required revision',deps[0]['rev'],flush=True)
else:
    sp.run(['lake','update'],check=True)
    sp.run(['lake','exe','cache','get'],check=True)
    # This mathlib revision lacks cached Lindemann objects. Build the
    # imported module and its transitive dependencies from pinned sources.
    sp.run(['lake','build','Mathlib.NumberTheory.Transcendental.Lindemann.Basic'],check=True)
    libs=sp.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
    lean=sp.check_output(['lake','env','which','lean'],text=True).strip()
env['LEAN_PATH']=str(out)+os.pathsep+libs
v=sp.check_output([lean,'--version'],text=True).strip()
print(v,flush=True)
assert Path('lean-toolchain').read_text().strip().split(':v')[-1] in v
print('Empty project output directory. Compiler arguments: lean -j1 -o fresh-audit/M.olean M.lean',flush=True)
print('index module axiom_reports source_sha256 compiler_log_sha256',flush=True)
def run(m):
    p=files[m]
    log=out/(m+'.log')
    with log.open('w') as f:
        rc=sp.run([lean,'-j1','-o',out/(m+'.olean'),p.name],env=env,stdout=f,stderr=sp.STDOUT,check=False)
    s=log.read_text()
    if rc.returncode:
        print(s, file=sys.stderr, flush=True)
        rc.check_returncode()
    a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",s)
    k=len(a)+s.count('does not depend on any axioms')
    assert not re.search(r"sorryAx|uses .sorry.|error:",s) and k==len(re.findall(r'#print\s+axioms\s+',p.read_text())),m
    for names in a:
        assert not set(re.split(r',\s*',names))-{'propext','Classical.choice','Quot.sound'},(m,names)
    return m,k,sha(p),sha(log)
ts=graphlib.TopologicalSorter(g)
ts.prepare()
results={}
with cf.ThreadPoolExecutor(args.j) as pool:
    pending=set()
    while ts.is_active():
        pending.update(pool.submit(run,m) for m in sorted(ts.get_ready()))
        done,pending=cf.wait(pending,return_when=cf.FIRST_COMPLETED)
        for job in done:
            m,k,digest,loghash=job.result()
            ts.done(m)
            results[m]=k
            print(len(results),m,k,digest,loghash,flush=True)
for name,modules in targets.items():
    print('PASS',name,'modules',len(modules),'axiom reports',sum(results[m] for m in modules),flush=True)
