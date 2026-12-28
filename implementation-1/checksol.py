# Independent check of SOL lines: python checksol.py tables/G.txt out/file.txt
# Rebuilds the options (same numbering as tri.cpp: base index * N^2 + a*N + b) and checks that the N^2 lines
# together with the 3N net lines and 3 sides form a projective plane of order N+1 (every two lines meet in exactly one point).
import sys, itertools
L=open(sys.argv[1]).read().split(); N=int(L[0]); M=[[int(L[1+i*N+j]) for j in range(N)] for i in range(N)]
base=[]
def rec(r,col,uc,us):
    if r==N: base.append(col[:]); return
    for c in range(1,N):
        if c in uc: continue
        s=M[r][c]
        if s in us: continue
        col[r]=c; uc.add(c); us.add(s); rec(r+1,col,uc,us); uc.discard(c); us.discard(s)
rec(1,[None]*N,set(),set())
def option(i):
    bi,ab=divmod(i,N*N); a,b=divmod(ab,N); col=base[bi]
    used={M[r][col[r]] for r in range(1,N)}; ms=[s for s in range(N) if s not in used][0]
    return frozenset([M[a][r]*N+M[col[r]][b] for r in range(1,N)]+[N*N+a,N*N+N+b,N*N+2*N+M[M[a][ms]][b]])
A,B,C=N*N+3*N,N*N+3*N+1,N*N+3*N+2
net=[frozenset([r*N+c for c in range(N)]+[N*N+r,A]) for r in range(N)]
net+=[frozenset([r*N+c for r in range(N)]+[N*N+N+c,B]) for c in range(N)]
net+=[frozenset([r*N+c for r in range(N) for c in range(N) if M[r][c]==s]+[N*N+2*N+s,C]) for s in range(N)]
net+=[frozenset([N*N+r for r in range(N)]+[B,C]),frozenset([N*N+N+c for c in range(N)]+[A,C]),frozenset([N*N+2*N+s for s in range(N)]+[A,B])]
k=0
for line in open(sys.argv[2]):
    if not line.startswith('SOL'): continue
    ids=list(map(int,line.split()[1:])); lines=[option(i) for i in ids]+net
    ok=len(ids)==N*N and len(set(lines))==N*N+3*N+3 and all(len(l)==N+2 for l in lines) and all(len(x&y)==1 for x,y in itertools.combinations(lines,2))
    k+=1; print('solution',k,'plane of order',N+1,':',ok)
