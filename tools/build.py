#!/usr/bin/env python3
"""Clean, pinned, direct Lean build with transitive export to three checkers.
From the unpacked project, run python3 tools/build.py --jobs 3 --replay.
Requires Lean and the pinned Lake dependency packages with a Mathlib cache.
No local .olean, including PFR or AddCombi, is taken from the working tree.
"""
from pathlib import Path
import argparse, concurrent.futures as fut, datetime, graphlib, hashlib, heapq
import json, os, re, shlex, shutil, subprocess as sp, sys, tempfile, time
ROOT = Path(__file__).resolve().parents[1]
F = ROOT
allowed = {'propext','Quot.sound','Classical.choice'}
local = {'Four','PFR','AddCombi'}
imp = re.compile(r'^(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([^\s-]+)',re.M)
def fname(m):
    return Path(m.replace('.','/')+'.lean')
def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def capture(*cmd,cwd=F,env=None):
    return sp.check_output(cmd,cwd=cwd,env=env,text=True).strip()
def require(test,ex):
    if not test: raise RuntimeError(ex)
def modules():
    imports={}
    def read(m):
        if m in imports: return
        deps=imp.findall((F/fname(m)).read_text())
        imports[m]=deps
        for d in deps:
            if d.partition('.')[0] in local: read(d)
    read('Four')
    return imports
def check_sources(log):
    imports=modules()
    names=list(imports)
    items=[fname(m) for m in names]+[Path(n) for n in ('Checks.lean','lake-manifest.json','lakefile.toml','lean-toolchain')]
    for lib in ('PFR','AddCombi'):
        pinned=(F/lib/'SHA256SUMS').read_text().splitlines()
        for row in pinned:
            h,fn=row.split()
            require(digest(F/fn)==h, 'Vendored file mismatch: '+fn)
        require({row.split()[1] for row in pinned if row.endswith('.lean')} == {str(f) for f in items if f.parts[0]==lib},
                'Unexpected vendored source list: '+lib)
    rx=re.compile(r'\b(sorry|sorryAx|admit|native_decide|axiom|(?<!add )unsafe|implemented_by|trustCompiler|skipKernelTC)\b')
    for f in items:
        if f.suffix=='.lean':
            hit=rx.search((F/f).read_text())
            require(hit is None, 'Source check failed: '+str(f))
    (log/'sources.sha256').write_text(''.join(f'{digest(F/f)}  {f}\n' for f in sorted(items)))
    roots=re.findall(r'^#print axioms (\S+)$',(F/'Checks.lean').read_text(),re.M)
    core={'Four.XOR.threshold','Four.XOR.Game.classValues_success','Four.question_1_1','Four.theorem_one','Four.corollary_two','Four.Three.Tensor.no_separation',
          'Four.Three.Contractions.POVMSupOne.classical','Four.polynomial_U3_all','Four.qualitative',
          'Four.quantitative','Four.Certificate.no_endomorphism','Four.Certificate.control_endomorphism'}
    require(core.issubset(roots) and len(roots)==len(set(roots)),'Missing or duplicate export root')
    (log/'roots.txt').write_text('\n'.join(roots)+'\n')
    dag={m:tuple(d for d in imports[m] if d in imports) for m in names}
    order=list(graphlib.TopologicalSorter(dag).static_order())
    (log/'dependencies.tsv').write_text('module\timports\n'+''.join(m+'\t'+' '.join(imports[m])+'\n' for m in order))
    print('Local compilation closure', {k:sum(m.partition('.')[0]==k for m in names) for k in sorted(local)},flush=True)
    return dag,items,roots
def setup(log,replay):
    env=dict(os.environ)
    env.pop('LEAN_PATH',None)
    env.pop('LEAN_SRC_PATH',None)
    env['LEAN_NUM_THREADS']='1'
    version=capture('lean','--version',env=env)
    require('eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version,'Expected official Lean v4.35.0')
    prefix=Path(capture('lean','--print-prefix',env=env)).resolve()
    env['PATH']=str(prefix/'bin')+os.pathsep+env['PATH']
    bins=['lean','lake']+(['leanexport','leanchecker','con-ron','nanoda_bin'] if replay else [])
    ident={b:digest(Path(shutil.which(b,path=env['PATH'])).resolve()) for b in bins}
    pins=json.loads((F/'lake-manifest.json').read_text())['packages']
    packages={p['name']:p['rev'] for p in pins}
    # Lake locates its own packages. Only their resolved library directories
    # (plus Lean's distribution) may remain on the dependency search path.
    search=capture('lake','env','printenv','LEAN_PATH',env=env).split(os.pathsep)
    expected={prefix/'lib/lean'}
    for lib,rev in packages.items():
        repo=(F/'.lake/packages'/lib).resolve()
        expected.add(repo/'.lake/build/lib/lean')
        require(capture('git','rev-parse','HEAD',cwd=repo)==rev, 'Wrong revision: '+lib)
        require(not capture('git','status','--porcelain','--untracked-files=no',cwd=repo),
                'Modified tracked files in '+lib)
    paths=list(dict.fromkeys((F/p).resolve() for p in search if p))
    paths=[p for p in paths if p!=(F/'.lake/build/lib/lean').resolve()]
    require(set(paths)==expected,'Unexpected library search path '+repr(paths))
    for p in paths:
        for lib in local:
            require(not (p/lib).exists() and not (p/(lib+'.olean')).exists(),'Library shadowing '+lib)
    # PFR.Mathlib is local. No global or developer project is added here.
    info={'lean':version,'lake':capture('lake','--version',env=env),
          'binaries_sha256':ident,'packages':packages,'python':sys.version.split()[0],
          'library_paths':[str(p) for p in paths]}
    (log/'environment.json').write_text(json.dumps(info,indent=2)+'\n')
    print(version,flush=True)
    return env,paths
def build(src,obj,log,env,dag,jobs):
    ts=graphlib.TopologicalSorter(dag)
    order=list(graphlib.TopologicalSorter(dag).static_order())
    height={m:0 for m in order}
    for m in reversed(order):
        for d in dag[m]: height[d]=max(height[d],height[m]+1)
    def compile_one(m):
        target=obj/fname(m).with_suffix('.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        cmd=['lean','-j1','-R','.']
        if m.partition('.')[0]!='Four':
            cmd+=['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
        else:
            cmd+=['-DwarningAsError=true']
        cmd+=['-o',str(target.relative_to(src)),str(fname(m))]
        start=time.monotonic()
        r=sp.run(cmd,env=env,cwd=src,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        return r.returncode,time.monotonic()-start,shlex.join(cmd),r.stdout
    ts.prepare()
    done,queue,running=0,[],{}
    with (log/'build.log').open('w',buffering=1) as fd, fut.ThreadPoolExecutor(max_workers=jobs) as pool:
        while ts.is_active():
            for m in ts.get_ready():heapq.heappush(queue,(-height[m],m))
            while queue and len(running)<jobs:
                m=heapq.heappop(queue)[1]
                running[pool.submit(compile_one,m)]=m
            for f in fut.wait(running,return_when=fut.FIRST_COMPLETED).done:
                m=running.pop(f)
                status,delta,cmd,output=f.result()
                done+=1
                print(f'[{done}/{len(dag)}] {cmd}\n{output}status {status} ({delta:.2f} s)',file=fd)
                if status:
                    print(output)
                    raise RuntimeError('Compilation failed at '+m)
                if done%15==0 or done==len(dag): print(done,'/',len(dag),m,flush=True)
                ts.done(m)
def inspect(src,log,env,roots):
    result=sp.run(['lean','-j1','-R','.','-DwarningAsError=true','Checks.lean'],cwd=src,env=env,
        stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    (log/'checks.log').write_text(result.stdout)
    require(result.returncode==0,'Check command failed: see checks.log')
    rows=re.findall(r"^'(.+?)' depends on axioms:\s*\[([^]]*)\]",result.stdout,re.M)
    pure=re.findall(r"^'(.+?)' does not depend on any axioms",result.stdout,re.M)
    actual={k:set(v.strip() for v in x.split(',')) for k,x in rows}
    actual.update({k:set() for k in pure})
    require(set(roots)==set(actual),'Axiom output and root list differ: '+repr(set(roots)^set(actual)))
    for n,used in actual.items():require(used<=allowed,'Unexpected axiom for '+n+': '+repr(used-allowed))
    (log/'axioms.tsv').write_text('declaration\taxioms\n'+
            ''.join(n+'\t'+', '.join(sorted(actual[n]))+'\n' for n in roots))
    print(len(roots),'axiom reports checked.',flush=True)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=3)
    parser.add_argument('--log',type=Path,default=ROOT/'runs'/datetime.datetime.now(datetime.UTC).strftime('%Y%m%dT%H%M%SZ'))
    parser.add_argument('--replay',action='store_true',help='Export transitive dependencies and check them three times')
    parser.add_argument('--ram',action='store_true',help='Use Linux memfd for the large temporary export')
    parser.add_argument('--plan',action='store_true',help='Source inventory, graph and integrity checks only')
    parser.add_argument('--probe',action='store_true',help='Also verify external installations but skip compilation')
    a=parser.parse_args()
    require(a.jobs>0,'Need a positive job count')
    log=a.log.resolve()
    log.mkdir(parents=True,exist_ok=False)
    start=time.monotonic()
    dag,items,roots=check_sources(log)
    if a.plan:return
    env,paths=setup(log,a.replay)
    if a.probe:return
    with tempfile.TemporaryDirectory(prefix='four-clean-') as tmp:
        src=Path(tmp).resolve()
        obj=src/'obj'
        obj.mkdir()
        for f in items:
            (src/f).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(F/f,src/f)
        env['LEAN_PATH']=os.pathsep.join(map(str,[obj]+paths))
        require(not list(src.rglob('*.olean')),'Local object found before build')
        build(src,obj,log,env,dag,a.jobs)
        inspect(src,log,env,roots)
        from closure import closure
        closure(log,env,src)
        if a.replay:
            cmd=[sys.executable,str(ROOT/'tools/replay.py'),'final','--log',str(log/'replay'),
                 '--mod','Four','--thm',*roots,'--jobs',str(min(a.jobs,3))]
            if a.ram: cmd+=['--ram']
            with (log/'replay.log').open('w') as f:
                sp.run(cmd,env=env,cwd=src,stdout=f,stderr=sp.STDOUT,check=True)
            print((log/'replay.log').read_text(),flush=True)
        for f in items: require(digest(F/f)==digest(src/f),'Source changed: '+str(f))
    summary={'modules':len(dag),'roots':len(roots),'clean':True,'triple_replay':a.replay,
             'seconds':round(time.monotonic()-start,2),'jobs':a.jobs,
             'source_list_sha256':digest(log/'sources.sha256')}
    (log/'success.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary,flush=True)
if __name__=='__main__':main()
