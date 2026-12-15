from pathlib import Path
import re,json,sys
if not __debug__:
 sys.exit("Run Python without -O to enable all comparisons.")
project=Path(__file__).resolve().parent
out=project/".lake"/"build"
def load(side):
 s=(out/(side+'.types')).read_text(encoding='utf8')
 s=re.sub(r'«_@»\.(Palomar|NilBohr)\.\w+',r'Module',s)
 s=re.sub(r'([\w]+\.Module) \d+\) "_hygCtx"\) "_hyg"\) \d+',r'\1 _hygCtx',s)
 return dict(i.split('\n',1) for i in s.split('@@@ ')[1:])
a,b=load('Solution'),load('Challenge')
assert a.keys()==b.keys() and len(a)==190
assert set(k for k in a if k.startswith('NilBohr.Submission.'))==set(json.loads((project/"comparator.json").read_text())['theorem_names'])
print('Matching names',len(a),'including',sum(k.startswith('NilBohr.Submission.') for k in a),'theorems')
for k in a:
 if a[k]!=b[k]:
  n=next((i for i,(x,y) in enumerate(zip(a[k],b[k])) if x!=y),0)
  print(k,repr(a[k][max(0,n-16):n+96]),repr(b[k][max(0,n-16):n+96]))
assert a==b
print("All normalized types and definition records match.")
