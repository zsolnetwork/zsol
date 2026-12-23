# Prints the subfield basis and embedding constants TB, RV, KB, THETA, CB7 of wide.c.
import itertools
M=(1<<64)-1
def kmul(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a>>64:a=(a&M)^0x1b
    return r
im=[kmul(1<<i,1<<i)^(1<<i) for i in range(64)];pre=[1<<i for i in range(64)];piv=[];r=0
for b in range(63,-1,-1):
    p=next((i for i in range(r,64) if im[i]>>b&1),-1)
    if p<0:continue
    im[p],im[r]=im[r],im[p];pre[p],pre[r]=pre[r],pre[p]
    for i in range(64):
        if i!=r and im[i]>>b&1: im[i]^=im[r];pre[i]^=pre[r]
    piv.append(b);r+=1
cb=[1]
for j in range(1,9):
    c=cb[-1];x=0
    for i in range(r):
        if c>>piv[i]&1:c^=im[i];x^=pre[i]
    cb.append(x)
tb=[kmul(kmul(cb[1] if k&1 else 1,cb[2] if k&2 else 1),cb[4] if k&4 else 1) for k in range(8)]
emb=[0]*256
for x in range(256):
    for k in range(8):
        if x>>k&1:emb[x]^=tb[k]
inv={v:i for i,v in enumerate(emb)}
assert len(inv)==256
mt=[[0]*256 for _ in range(256)]
for a in range(8):
    for b in range(256): mt[1<<a][b]=inv[kmul(tb[a],emb[b])]
for a in range(1,256):
    l=a&-a
    if a!=l:
        for b in range(256): mt[a][b]=mt[l][b]^mt[a^l][b]
def w(x):
    r=0
    for i in range(8):
        if x>>i&1:r^=cb[i]
    return inv[r]
def rank(vs):
    bs=[]
    for v in vs:
        for b in bs:v=min(v,v^b)
        if v:bs.append(v)
    return len(bs)
sol=[]
for a,b,c in itertools.combinations(range(1,256),3):
    d=1^a^b^c
    if d<=c:continue
    cr=[mt[a][b],mt[a][c],mt[a][d],mt[b][c],mt[b][d],mt[c][d]]
    if rank(cr)>4:continue
    if rank(cr+[mt[x][x] for x in (a,b,c,d)])==rank(cr)+4: sol.append((sum(bin(x).count('1') for x in (a,b,c,d)),(a,b,c,d)))
sol.sort();print("// RMFE (4,8) solutions with sum 1:",len(sol))
v=sol[0][1]
pairs=list(itertools.combinations(range(4),2));cr=[mt[v[i]][v[j]] for i,j in pairs]
bi=next(s for s in itertools.combinations(range(6),4) if rank([cr[i] for i in s])==4)
def comb(x):
    for m in range(16):
        y=0
        for k in range(4):
            if m>>k&1:y^=cr[bi[k]]
        if y==x:return m
def tr(x):
    s=0
    for _ in range(8): s^=x;x=mt[x][x]
    return s
theta=[next(t for t in range(256) if all(tr(mt[t][c])==0 for c in cr) and all(tr(mt[t][mt[v[j]][v[j]]])==(i==j) for j in range(4))) for i in range(4)]
H=lambda l:",".join("0x%xULL"%emb[x] for x in l)
print("static const u64 TB[8]={%s},RV[4]={%s},KB[4]={%s},THETA[4]={%s},CB7=0x%xULL;"%(H([1<<k for k in range(8)]),H(v),H([cr[i] for i in bi]),H(theta),cb[7]))
