// Independent check: binary CSP. Variables = missing cells (a,b); values = partial transversals with missing cell (a,b).
// Forward checking (AND of every unassigned domain with the compatibility table) + branching on the smallest domain.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <atomic>
#include <thread>
#include <mutex>
#include <random>
#include <chrono>
#include <map>
#include <cmath>
using namespace std; typedef uint64_t u64; typedef unsigned char u8;
static int N,V,S,G3=0,M,W; // V=N*N, S=sum of all elements, M=number of values, W=number of words
static int add_(int a,int b){ return G3? ((a/3+b/3)%3)*3+(a%3+b%3)%3 : (a+b)%N; }
static int neg_(int a){ for(int b=0;b<N;b++) if(add_(a,b)==0) return b; return -1; }
static int A[16][16],Ng[16];
static vector<vector<u8>> val;            // value: increasing list of cells (x*N+y); row 0 and column 0 are missing
static vector<u64> C;                     // C[d][t][w] : compatibility of value t at position 0 with value t' at position d
static inline u64* row(int d,int t){ return &C[((size_t)d*M+t)*W]; }
static int cellT(int c,int d){ return A[c/N][d/N]*N+A[c%N][d%N]; }
static int diffT[256][256];               // diffT[u][p] = u-p
static vector<int> type_,orbsz; static vector<int> rep; static int nt;

static void gen(){
  vector<int> y(N); 
  auto rec=[&](auto&&self,int x,int uy,int uz)->void{
    if(x==N){ int mz=0; while(uz>>mz&1) mz++; if(mz!=S){fprintf(stderr,"missing symbol mismatch\n");exit(1);}
      vector<u8> v; for(int i=1;i<N;i++) v.push_back(i*N+y[i]); val.push_back(v); return; }
    for(int j=1;j<N;j++) if(!(uy>>j&1)){ int z=A[x][j]; if(uz>>z&1) continue; y[x]=j; self(self,x+1,uy|1<<j,uz|1<<z);} };
  rec(rec,1,1,0); M=val.size(); W=(M+63)/64;
}
static void build(){
  C.assign((size_t)V*M*W,0);
  for(int d=1;d<V;d++){
    int da=d/N,db=d%N; bool zero = da==0||db==0||A[da][db]==0; // they meet on a side
    vector<u64> B((size_t)V*W,0);
    for(int t=0;t<M;t++) for(u8 c:val[t]) B[(size_t)cellT(c,d)*W+(t>>6)]|=1ull<<(t&63);
    for(int t=0;t<M;t++){ vector<u64> o(W,0),w2(W,0);
      for(u8 c:val[t]){ u64*b=&B[(size_t)c*W]; for(int w=0;w<W;w++){ w2[w]|=o[w]&b[w]; o[w]|=b[w]; } }
      u64*r=row(d,t); for(int w=0;w<W;w++) r[w]= zero? ~o[w] : (o[w]&~w2[w]);
      if(M&63) r[W-1]&=(1ull<<(M&63))-1; }
  }
}
static void orbits(){
  map<vector<u8>,int> idx; for(int t=0;t<M;t++) idx[val[t]]=t;
  vector<int> uf(M); for(int i=0;i<M;i++) uf[i]=i;
  auto find=[&](int x){ while(uf[x]!=x) x=uf[x]=uf[uf[x]]; return x; };
  // automorphisms (all additive bijections, determined by the images of the generators)
  vector<vector<int>> aut;
  if(!G3){ for(int u=1;u<N;u++){ vector<int> f(N); int m=0; for(int i=0;i<N;i++){ f[i]=u*i%N; m|=1<<f[i]; } if(m==(1<<N)-1) aut.push_back(f);} }
  else for(int p=1;p<9;p++) for(int q=1;q<9;q++){ vector<int> f(9); int m=0; for(int i=0;i<9;i++){ int r=0; for(int k=0;k<i/3;k++) r=A[r][p]; for(int k=0;k<i%3;k++) r=A[r][q]; f[i]=r; m|=1<<r;} if(m==511) aut.push_back(f);}
  auto apply=[&](int t,auto&&F){ vector<int> cs; int ux=0,uy=0; for(u8 c:val[t]){ int x=c/N,y=c%N,w=Ng[A[x][y]]; int nx,ny; F(x,y,w,nx,ny); cs.push_back(nx*N+ny); ux|=1<<nx; uy|=1<<ny; }
    int mx=0,my=0; while(ux>>mx&1) mx++; while(uy>>my&1) my++; vector<u8> v; for(int c:cs) v.push_back(A[c/N][Ng[mx]]*N+A[c%N][Ng[my]]); sort(v.begin(),v.end());
    auto it=idx.find(v); if(it==idx.end()){fprintf(stderr,"symmetry not closed\n");exit(1);} return it->second; };
  for(int t=0;t<M;t++){ for(auto&f:aut) uf[find(t)]=find(apply(t,[&](int x,int y,int w,int&nx,int&ny){nx=f[x];ny=f[y];}));
    uf[find(t)]=find(apply(t,[&](int x,int y,int w,int&nx,int&ny){nx=y;ny=x;}));
    uf[find(t)]=find(apply(t,[&](int x,int y,int w,int&nx,int&ny){nx=y;ny=w;})); }
  map<int,vector<int>> o; for(int t=0;t<M;t++) o[find(t)].push_back(t);
  vector<vector<int>> os; for(auto&k:o) os.push_back(k.second);
  sort(os.begin(),os.end(),[](const vector<int>&a,const vector<int>&b){ return a.size()!=b.size()? a.size()>b.size(): a[0]<b[0]; });
  nt=os.size(); type_.assign(M,0); for(int i=0;i<nt;i++){ rep.push_back(os[i][0]); orbsz.push_back(os[i].size()); for(int t:os[i]) type_[t]=i; }
}
// is it a plane: build N*N+3N+3 points and N*N+3N+3 lines and count all pairs of points
static bool isPlane(const vector<int>&asg){
  int P=V+3*N+3; vector<vector<int>> L; int X=V,Y=V+N,Z=V+2*N,T=V+3*N;
  for(int a=0;a<N;a++){ vector<int> l1{T,X+a},l2{T+1,Y+a},l3{T+2,Z+a}; for(int c=0;c<V;c++){ if(c/N==a) l1.push_back(c); if(c%N==a) l2.push_back(c); if(A[c/N][c%N]==a) l3.push_back(c);} L.push_back(l1);L.push_back(l2);L.push_back(l3);}
  vector<int> s1{T+1,T+2},s2{T,T+2},s3{T,T+1}; for(int a=0;a<N;a++){s1.push_back(X+a);s2.push_back(Y+a);s3.push_back(Z+a);} L.push_back(s1);L.push_back(s2);L.push_back(s3);
  for(int p=0;p<V;p++){ vector<int> l; int mx=(1<<N)-1,my=mx,mz=mx; for(u8 c:val[asg[p]]){ int q=cellT(c,p); l.push_back(q); mx&=~(1<<(q/N)); my&=~(1<<(q%N)); mz&=~(1<<A[q/N][q%N]); }
    if(__builtin_popcount(mx)!=1||__builtin_popcount(my)!=1||__builtin_popcount(mz)!=1) return false;
    l.push_back(X+__builtin_ctz(mx)); l.push_back(Y+__builtin_ctz(my)); l.push_back(Z+__builtin_ctz(mz)); L.push_back(l);}
  if((int)L.size()!=P) return false; vector<int> cnt(P*P,0);
  for(auto&l:L){ if((int)l.size()!=N+2) return false; for(int a:l) for(int b:l) if(a!=b) cnt[a*P+b]++; }
  for(int a=0;a<P;a++) for(int b=0;b<P;b++) if(a!=b&&cnt[a*P+b]!=1) return false; return true;
}
// number all conditions "exactly one line through two points": missing cell / (point, side point) x3 / pairs of points
static int NC; static int CPL; static vector<uint16_t> cid; // cid[(u*M+t)*CPL+j]
static int KL=80; // number of conditions passed on to the children
static int SELD=3, KP=1; // at depth <= SELD choose the smallest branching among all conditions. KP=0: do not count the pair conditions
static void cons(){
  int k=N-1; CPL=1+3*k+k*(k-1)/2; int base=V+3*V*N; vector<int> pid(V*V,-1); int np=base;
  for(int p=0;p<V;p++) for(int q=p+1;q<V;q++){ if(p/N==q/N||p%N==q%N||A[p/N][p%N]==A[q/N][q%N]) continue; pid[p*V+q]=np++; }
  NC=np; cid.assign((size_t)V*M*CPL,0);
  for(int u=0;u<V;u++) for(int t=0;t<M;t++){ uint16_t*r=&cid[((size_t)u*M+t)*CPL]; vector<int> c; for(u8 x:val[t]) c.push_back(cellT(x,u)); sort(c.begin(),c.end());
    int a=u/N,b=u%N,z=A[A[a][b]][S]; *r++=u; for(int x:c){ *r++=V+x*N+a; *r++=V+V*N+x*N+b; *r++=V+2*V*N+x*N+z; } for(int i=0;i<k;i++) for(int j=i+1;j<k;j++) *r++=pid[c[i]*V+c[j]]; }
}
struct Srch{ vector<uint16_t> cn; vector<u64> skip; u64 selN=0,placed=0; double selT=0;
  struct Lst{ vector<int> of; vector<uint32_t> it; }; vector<Lst> Ls; vector<int> ord; vector<int> slot;
  // depth <= SELD: count the candidates of every condition and store the candidate lists of the KL smallest in Ls[l]. false if some condition has no candidate
  bool full(int l){ Lst&L=Ls[l]; L.of.assign(1,0); L.it.clear();
    int lim= KP? CPL : 1+3*(N-1); int nc= KP? NC : V+3*V*N; cn.assign(nc,0);
    for(int u=0;u<V;u++) if(asg[u]>=0){ const uint16_t*r=&cid[((size_t)u*M+asg[u])*CPL]; for(int j=0;j<lim;j++) cn[r[j]]=60000; } // satisfied conditions
    for(u8 u:un[l]){ const u64*d=&D[l][(size_t)u*W]; for(int w=0;w<W;w++) for(u64 x=d[w];x;x&=x-1){ const uint16_t*r=&cid[((size_t)u*M+w*64+__builtin_ctzll(x))*CPL]; for(int j=0;j<lim;j++) if(cn[r[j]]<59000) cn[r[j]]++; } }
    ord.clear(); for(int i=0;i<nc;i++) if(cn[i]<59000){ if(i>=V&&i<V+3*V*N){ int k=(i-V)/(V*N),x=((i-V)%(V*N))/N,a=(i-V)%N; int o= k==0?x/N : k==1? x%N : A[x/N][x%N]; if(o==a) continue; } if(cn[i]==0) return false; ord.push_back(i); }
    auto cmp=[&](int a,int b){return cn[a]!=cn[b]?cn[a]<cn[b]:a<b;}; int k=min<int>(KL,ord.size()); partial_sort(ord.begin(),ord.begin()+k,ord.end(),cmp); 
    slot.assign(nc,-1); vector<int> pos(k); int tot=0; for(int i=0;i<k;i++){ slot[ord[i]]=i; pos[i]=tot; tot+=cn[ord[i]]; L.of.push_back(tot); } L.it.resize(tot);
    for(u8 u:un[l]){ const u64*d=&D[l][(size_t)u*W]; for(int w=0;w<W;w++) for(u64 x=d[w];x;x&=x-1){ int t=w*64+__builtin_ctzll(x); const uint16_t*r=&cid[((size_t)u*M+t)*CPL]; for(int j=0;j<lim;j++){ int q=slot[r[j]]; if(q>=0) L.it[pos[q]++]=(uint32_t)u<<16|t; } } }
    return true; }
  // after adding line (p,t), filter the candidates of the inherited conditions. false if an unsatisfied condition has no candidate left
  bool filt(int l,int p,int t){ const Lst&a=Ls[l]; Lst&b=Ls[l+1]; b.of.assign(1,0); b.it.resize(a.it.size()); uint32_t me=(uint32_t)p<<16|t; int n=0; uint32_t*o=b.it.data();
    const u64*rw[256]; memset(rw,0,sizeof(void*)*V);
    for(size_t i=0;i+1<a.of.size();i++){ int s0=n; bool sat=false; for(int j=a.of[i];j<a.of[i+1];j++){ uint32_t e=a.it[j]; if(e==me){ sat=true; break; } int u=e>>16,tt=e&65535; const u64*r=rw[u]; if(!r) r=rw[u]=row(diffT[u][p],t); o[n]=e; n+= r[tt>>6]>>(tt&63)&1; }
      if(sat){ n=s0; continue; } if(n==s0) return false; b.of.push_back(n); }
    b.it.resize(n); return true; }
  // build the list of branching candidates (variable, value). empty if some condition cannot be satisfied
  void select(int l,vector<pair<int,int>>&br){ br.clear(); if((int)Ls.size()<V+2) Ls.resize(V+2);
    if(l<=SELD){ selN++; if(!full(l)) return; }
    const Lst&L=Ls[l]; int bs=pc[l][un[l][0]],bi=-1; for(size_t i=0;i+1<L.of.size();i++) if(L.of[i+1]-L.of[i]<bs){ bs=L.of[i+1]-L.of[i]; bi=i; }
    if(bi>=0){ for(int j=L.of[bi];j<L.of[bi+1];j++) br.push_back({(int)(L.it[j]>>16),(int)(L.it[j]&65535)}); return; }
    int p=un[l][0]; const u64*d=&D[l][(size_t)p*W]; for(int w=0;w<W;w++) for(u64 x=d[w];x;x&=x-1) br.push_back({p,w*64+__builtin_ctzll(x)}); }
  vector<vector<u64>> D; vector<vector<int>> pc; vector<vector<u8>> un; vector<int> asg; 
  u64 nodes=0,sols=0,bad=0; double wsum=0; int caseT=-1; vector<u64> byDepth; vector<int> firstSol;
  Srch():D(V+2,vector<u64>((size_t)V*W)),pc(V+2,vector<int>(V)),un(V+2),asg(V,-1),byDepth(V+2,0){}
  void init(int minType){ caseT=minType; for(int u=0;u<V;u++){ u64*d=&D[0][(size_t)u*W]; memset(d,0,W*8); int k=0; for(int t=0;t<M;t++) if(type_[t]>=minType){ d[t>>6]|=1ull<<(t&63); k++; } pc[0][u]=k; } un[0].clear(); for(int u=0;u<V;u++) un[0].push_back(u); fill(asg.begin(),asg.end(),-1); }
  // at level l assign value t to variable p and build level l+1. false if a domain becomes empty
  bool place(int l,int p,int t){ nodes++; byDepth[l+1]++; if(l>0&&l+1>SELD&&!filt(l,p,t)) return false; placed++;
    un[l+1].clear(); const u64*s=D[l].data(); u64*o=D[l+1].data();
    for(u8 u:un[l]) if(u!=p){ const u64*a=s+(size_t)u*W,*c=row(diffT[u][p],t); u64*r=o+(size_t)u*W; int k=0;
      for(int w=0;w<W;w++){ r[w]=a[w]&c[w]; k+=__builtin_popcountll(r[w]); }
      if(!k) return false; pc[l+1][u]=k; un[l+1].push_back(u); }
    asg[p]=t;
    sort(un[l+1].begin(),un[l+1].end(),[&](u8 a,u8 b){return pc[l+1][a]!=pc[l+1][b]?pc[l+1][a]<pc[l+1][b]:a<b;});
    return true; }
  void vals(int l,int p,vector<int>&v){ v.clear(); const u64*d=&D[l][(size_t)p*W]; for(int w=0;w<W;w++) for(u64 x=d[w];x;x&=x-1) v.push_back(w*64+__builtin_ctzll(x)); }
  void leaf(){ sols++; if(!isPlane(asg)) bad++; if(firstSol.empty()) firstSol=asg; int n=0; if(caseT>=0){ for(int u=0;u<V;u++) n+=type_[asg[u]]==caseT; wsum+=(double)V*orbsz[caseT]/n; } }
  void dfs(int l){ if(un[l].empty()){ leaf(); return; } vector<pair<int,int>> v; select(l,v); for(auto&e:v) if(place(l,e.first,e.second)){ dfs(l+1); asg[e.first]=-1; } }
};
static double now(){ return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
int main(int c,char**v){
  if(c<3){ printf("csp <N|z3z3> info|full|sym|est|run ...\n"); return 1; }
  if(!strcmp(v[1],"z3z3")){ N=9; G3=1; } else N=atoi(v[1]); string mode=v[2]; V=N*N;
  for(int a=0;a<N;a++) for(int b=0;b<N;b++) A[a][b]=add_(a,b); for(int a=0;a<N;a++) Ng[a]=neg_(a); S=0; for(int a=0;a<N;a++) S=A[S][a];
  for(int u=0;u<V;u++) for(int p=0;p<V;p++) diffT[u][p]=A[u/N][Ng[p/N]]*N+A[u%N][Ng[p%N]];
  gen(); if(!M){ printf("N=%s candidates=0: no solution\n",v[1]); return 0; } orbits(); double t0=now(); 
  // number of full transversals (length N): values that contain every symbol after adding the missing cell (all of them when S==0)
  printf("# group=%s near-transversals(missing cell fixed)=%d total marked=%d full transversals=%d types=%d sizes:",v[1],M,M*V,S==0?M*V/N:0,nt); if(nt<=100) for(int x:orbsz) printf(" %d",x); puts(""); fflush(stdout);
  if(mode=="info") return 0;
  if(getenv("SELD")) SELD=atoi(getenv("SELD")); if(getenv("KP")) KP=atoi(getenv("KP")); if(getenv("KL")) KL=atoi(getenv("KL"));
  build(); cons();
  if(mode=="check"){ // random comparison of the compatibility table and the condition numbering with a naive count
    mt19937_64 R(7); u64 n=0,ones=0; for(int q=0;q<20000000;q++){ int u=R()%V,p=R()%V; if(u==p) continue; int t=R()%M,t2=R()%M; int k=0; for(u8 a:val[t]) for(u8 b:val[t2]) k+= (A[a/N][p/N]==A[b/N][u/N] && A[a%N][p%N]==A[b%N][u%N]);
      int a=p/N,b=p%N,z=A[A[a][b]][S],a2=u/N,b2=u%N,z2=A[A[a2][b2]][S]; k+=(a==a2)+(b==b2)+(z==z2); bool ok=k==1; bool tb=row(diffT[u][p],t)[t2>>6]>>(t2&63)&1; if(ok!=tb){ printf("MISMATCH\n"); return 1; } n++; ones+=ok; }
    vector<int> cc(NC,0); for(size_t i=0;i<cid.size();i++) cc[cid[i]]++; int zero=0,lo=1<<30,hi=0; for(int i=0;i<NC;i++){ if(!cc[i]) zero++; else lo=min(lo,cc[i]),hi=max(hi,cc[i]); }
    printf("check: %llu random pairs agree (compatible %.4f); conditions %d, never-hit %d (expected non-conditions %d), candidates per condition %d..%d\n",(unsigned long long)n,(double)ones/n,NC,zero,3*V,lo,hi); return 0; }
  if(mode=="full"){ Srch s; s.init(0); s.caseT=-1; s.dfs(0); printf("full: solutions=%llu notplane=%llu nodes=%llu %.1fs\n",(unsigned long long)s.sols,(unsigned long long)s.bad,(unsigned long long)s.nodes,now()-t0); return 0; }
  if(mode=="sym"){ double w=0; u64 n=0,so=0,bad=0; for(int i=0;i<nt;i++){ Srch s; s.init(i); if(s.place(0,0,rep[i])) s.dfs(1); w+=s.wsum; n+=s.nodes; so+=s.sols; bad+=s.bad; }
    printf("sym: found=%llu notplane=%llu weighted total=%.3f nodes=%llu %.1fs\n",(unsigned long long)so,(unsigned long long)bad,w,(unsigned long long)n,now()-t0); return 0; }
  if(mode=="est"){ // Knuth random probes: est <case|-1> <probes> [seed]
    int cs=atoi(v[3]),pr=atoi(v[4]); mt19937_64 R(c>5?atoi(v[5]):1); Srch s; vector<double> e(V+2,0),tp(V+2,0),ts(V+2,0); double tot=0,sec=0; vector<pair<int,int>> vv,ok; 
    for(int i=0;i<nt;i++){ if(cs>=0&&i!=cs) continue; s.init(i); if(!s.place(0,0,rep[i])) continue; double ct=0,cs2=0;
      for(int q=0;q<pr;q++){ double w=1; int l=1; while(!s.un[l].empty()){ double t1=now(); s.select(l,vv); ok.clear(); double t2=now(); for(auto&x:vv) if(s.place(l,x.first,x.second)){ ok.push_back(x); s.asg[x.first]=-1; } double t3=now(); ts[l]+=w*(t2-t1)/pr; tp[l+1]+=w*(t3-t2)/pr; ct+=w*vv.size(); cs2+=w*(t3-t1); e[l+1]+=w*vv.size()/pr; if(ok.empty()) break; auto x=ok[R()%ok.size()]; w*=ok.size(); s.place(l,x.first,x.second); l++; } fill(s.asg.begin(),s.asg.end(),-1); s.asg[0]=rep[i]; }
      ct/=pr; cs2/=pr; tot+=ct; sec+=cs2; if(i%8==0) printf("case %d est nodes %.3g sec %.3g\n",i,ct,cs2); fflush(stdout); }
    printf("SELD=%d KP=%d total est nodes %.4g  CPU hours %.4g\n",SELD,KP,tot,sec/3600); for(int l=0;l<V;l++) if(e[l]>0) printf(" depth %d: nodes %.3g place %.3g h select(before) %.3g h\n",l,e[l],tp[l]/3600,l?ts[l-1]/3600:0); return 0; }
  if(mode=="run"){ // run <threads> <M> <dir> [case lo hi]: chunk=(case i, index of the second value mod K)
    int th=atoi(v[3]),K=atoi(v[4]); string dir=v[5]; int lo=c>6?atoi(v[6]):0,hi=c>7?atoi(v[7]):nt; atomic<int> nx(lo*K); mutex mu; vector<thread> T;
    for(int q=0;q<th;q++) T.emplace_back([&]{ Srch s; for(;;){ int j=nx++; if(j>=hi*K) return; int i=j/K,r=j%K; char fn[600]; snprintf(fn,600,"%s/c%03d_%03d.txt",dir.c_str(),i,r); if(FILE*f=fopen(fn,"r")){ fclose(f); continue; }
        double t1=now(); s.nodes=s.sols=s.bad=0; s.wsum=0; s.firstSol.clear(); int total=0,mine=0; s.init(i); if(s.place(0,0,rep[i])){ vector<pair<int,int>> vv; s.select(1,vv); total=vv.size(); for(int k=r;k<total;k+=K){ mine++; if(s.place(1,vv[k].first,vv[k].second)){ s.dfs(2); s.asg[vv[k].first]=-1; } } }
        string tmp=string(fn)+".tmp"; FILE*f=fopen(tmp.c_str(),"w"); fprintf(f,"case %d part %d/%d branches %d of %d nodes %llu solutions %llu notplane %llu weighted %.6f sec %.1f DONE\n",i,r,K,mine,total,(unsigned long long)s.nodes,(unsigned long long)s.sols,(unsigned long long)s.bad,s.wsum,now()-t1); if(!s.firstSol.empty()){ fprintf(f,"sol"); for(int x:s.firstSol) fprintf(f," %d",x); fprintf(f,"\n"); } fclose(f); rename(tmp.c_str(),fn);
        lock_guard<mutex> g(mu); printf("%s nodes %llu sols %llu %.1fs\n",fn,(unsigned long long)s.nodes,(unsigned long long)s.sols,now()-t1); fflush(stdout); } });
    for(auto&t:T) t.join(); puts("END"); return 0; }
}
