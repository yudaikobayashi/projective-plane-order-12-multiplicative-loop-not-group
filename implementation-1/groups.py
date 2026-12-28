# Cayley tables (identity = 0) -> tables/<name>.txt
import itertools, os
def ab(*ms):
    els=list(itertools.product(*[range(m) for m in ms])); idx={g:i for i,g in enumerate(els)}
    return [[idx[tuple((a[i]+b[i])%ms[i] for i in range(len(ms)))] for b in els] for a in els]
def semi(n,m,k):  # Z_n x| Z_m, b a b^-1 = a^k ; elements a^i b^j
    els=[(i,j) for i in range(n) for j in range(m)]; idx={g:i for i,g in enumerate(els)}
    def mul(x,y): return ((x[0]+pow(k,x[1],n)*y[0])%n,(x[1]+y[1])%m)
    return [[idx[mul(a,b)] for b in els] for a in els]
def q8():
    els=[(i,j) for j in range(2) for i in range(4)]
    def mul(x,y):
        i,j=x;k,l=y; ii=(i+(k if j==0 else -k))%4; jj=j+l
        if jj==2: ii=(ii+2)%4; jj=0
        return (ii,jj)
    idx={g:i for i,g in enumerate(els)}
    return [[idx[mul(a,b)] for b in els] for a in els]
T={f'Z{n}':ab(n) for n in range(2,16)}
T['Z2^2']=ab(2,2); T['Z2xZ4']=ab(2,4); T['Z2^3']=ab(2,2,2); T['Z3^2']=ab(3,3)
T['S3']=semi(3,2,2); T['D4']=semi(4,2,3); T['D5']=semi(5,2,4); T['Q8']=q8()
def check(M):
    n=len(M)
    assert all(M[0][i]==i and M[i][0]==i for i in range(n))
    assert all(sorted(r)==list(range(n)) for r in M)
    assert all(M[M[a][b]][c]==M[a][M[b][c]] for a in range(n) for b in range(n) for c in range(n))
os.makedirs('tables',exist_ok=True)
for k,M in T.items():
    check(M); open(f'tables/{k}.txt','w').write(f"{len(M)}\n"+"\n".join(" ".join(map(str,r)) for r in M)+"\n")
print(len(T),'tables')
