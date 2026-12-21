#!/usr/bin/env python3
"""Index proof dependencies without modifying any mathematical module.
No outputs of this reporting utility are used to elaborate or check theorems.
Run inside a Lean environment, passing a log directory containing roots.txt.
"""
from pathlib import Path
import collections, gzip, os, json, subprocess, sys, tempfile
here=Path(__file__).resolve().parent
def closure(log,env,src):
    roots=(log/'roots.txt').read_text().splitlines()
    template=(here/'Closure.lean.in').read_text()
    with tempfile.TemporaryDirectory(prefix='four-index-') as tmp:
        work=Path(tmp)
        f=work/'Traverse.lean'
        f.write_text(template.replace('CONSTANTS',', '.join(chr(96)+n for n in roots)))
        dest=work/'constants.tsv'
        tool=subprocess.run(['lean','-j1',str(f)],env=dict(env,CLOSURE_OUT=str(dest)),cwd=src,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        (log/'index.log').write_text(tool.stdout)
        if tool.returncode:
            raise RuntimeError('Cannot index environment, see index.log')
        node={}
        with dest.open() as inp:
            for row in inp:
                n,m,k,*deps=row.rstrip('\n').split('\t')
                if n in node: raise ValueError(n)
                node[n]=(m,k,sorted(set(deps)))
    # These are actual Lean constants referenced by type or body. This object
    # graph need not be acyclic at the level of inductive definitions.
    for n,(m,k,refs) in node.items():
        for v in refs:
            if v not in node:raise ValueError((n,v))
    axioms=sorted(n for n,(_,k,_) in node.items() if k=='axiom')
    if set(axioms)-{'Classical.choice','Quot.sound','propext'}:raise ValueError(axioms)
    def walk(initial,frontier=False):
        seen,cut,stack=set(),set(),[initial]
        while stack:
            n=stack.pop()
            if n in seen:continue
            seen.add(n)
            if frontier and n!=initial and n in root_set:
                cut.add(n)
                continue
            stack.extend(node[n][2])
        return (seen,cut)
    root_set=set(roots)
    count=collections.Counter()
    with (log/'terms.tsv.gz').open('wb') as out, gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0,compresslevel=7) as g:
        g.write(b'name\tmodule\tkind\tdirect references (tab-separated)\n')
        for n in sorted(node):
            m,k,refs=node[n]
            count[k]+=1
            g.write(('\t'.join([n,m,k,*refs])+'\n').encode())
    with (log/'routes.tsv').open('w') as f:
        print('theorem','constants','local theorems','PFR','AddCombi','axioms','next selected dependencies',sep='\t',file=f)
        for r in roots:
            if node[r][1]!='theorem': raise ValueError('Not a theorem: '+r)
            reach,_=walk(r)
            _,cut=walk(r,True)
            mods=[node[v][0].partition('.')[0] for v in reach]
            local=sum(1 for v in reach if node[v][1]=='theorem' and node[v][0].startswith('Four.'))
            print(r,len(reach),local,mods.count('PFR'),mods.count('AddCombi'),
                  ','.join(v for v in axioms if v in reach),' '.join(sorted(cut)),sep='\t',file=f)
    summary=dict(roots=len(roots),constants=len(node),kinds=dict(sorted(count.items())),axioms=axioms)
    (log/'terms.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary,flush=True)
if __name__=='__main__':
    closure(Path(sys.argv[1]).resolve(),dict(os.environ),Path.cwd())
