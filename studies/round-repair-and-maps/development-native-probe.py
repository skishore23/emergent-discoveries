def match(v,k):
 if not k: yield (); return
 if len(v)<2*k:return
 a,*r=v
 yield from match(r,k)
 for b in r:
  for tail in match([x for x in r if x!=b],k-1):yield ((a,b),)+tail
def cyc(p):
 seen=set(); out=[]
 for i in range(len(p)):
  if i in seen:continue
  s=0
  while i not in seen:seen.add(i);s+=1;i=p[i]
  out.append(s)
 return sorted(out)
for a,L in [([3,5],2),([3,3],2),([2,2,3,5],6)]:
 p=[]
 for t in a:
  r=len(p);p.extend([*range(r+1,r+t),r])
 tgt=[L]*(len(p)//L)
 hit=[]
 for k in range(len(p)//2+1):
  for m in match(list(range(len(p))),k):
   q=p[:]
   for i,j in m:q[i],q[j]=q[j],q[i]
   if cyc(q)==tgt:hit.append((k,m));break
 print(a,L,hit)
