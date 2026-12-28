// trinet.cpp - triangle net: planes of order N+1 whose "triangle 3-net" (points off a triangle ABC,
// lines through A, B, C) is the Cayley table of a group G of order N.
// The other N^2 lines are partial transversals of length N-1 (missing row mr, column mc, symbol ms).
// Points: cells r*N+c (N^2), side points: N^2+r (on BC), N^2+N+c (on CA), N^2+2N+s (on AB).
// A plane <=> N^2 partial transversals, each pair sharing exactly one point (cell or side point).
// Exact cover: items = pairs of points not on a common net line / side; option covers C(N+2,2) pairs.
// usage: tri table.txt mode [args]
//   mode orbits            : print orbit sizes of options under the autoparatopism group
//   mode all  out          : no symmetry reduction, count all solutions (small N only)
//   mode case k out [maxsol]: solutions containing rep of orbit rank k and no option of orbit rank < k
// Orbits ranked by size (largest first), ties by smallest option index.
#include <bits/stdc++.h>
#include <x86intrin.h>
using namespace std;
typedef unsigned long long u64;
int N, NP; vector<vector<int>> M; vector<int> inv_;
struct Opt { vector<int> pts; }; // sorted points, N+2
vector<Opt> opts;
typedef array<u64,4> Key;
struct KH{ size_t operator()(const Key&k)const{ u64 h=k[0]*0x9E3779B97F4A7C15ULL; h^=k[1]*0xC2B2AE3D27D4EB4FULL+(h<<7); h^=k[2]*0x165667B19E3779F9ULL+(h>>3); h^=k[3]*0x27D4EB2F165667C5ULL+(h<<11); return h; } };
Key keyOf(const vector<int>&p){ Key k={0,0,0,0}; for(int x:p) k[x>>6]|=1ULL<<(x&63); return k; }
int cellId(int r,int c){return r*N+c;}
// base enumeration
vector<vector<int>> baseCols; // col for rows 1..N-1
void enumBase(){
  vector<int> col(N,-1); vector<char> uc(N,0), us(N,0);
  function<void(int)> rec=[&](int r){
    if(r==N){ baseCols.push_back(col); return; }
    for(int c=1;c<N;c++) if(!uc[c]){ int s=M[r][c]; if(us[s]) continue; uc[c]=1; us[s]=1; col[r]=c; rec(r+1); uc[c]=0; us[s]=0; }
  };
  rec(1);
}
// ---- list-based solver (tl.cpp). Alive options = those sharing exactly one point with every chosen option.
int K, nItems; vector<vector<int>> pid;
vector<array<u64,4>> omask; vector<unsigned short> oitems; // per option K items
vector<char> covered; vector<int> cnt;
long long nodes=0, sols=0, maxsol=0; vector<int> chosen; FILE* fout; vector<int> forcedList;
bool stopFlag=false; set<int> doneBr; FILE* fprog=0; int brMod=1, brOff=0; long long accN=0, accS=0; bool allBr=true;
struct Ent{ Key m; int id; }; vector<vector<Ent>> lists; int need; // need = N*N lines in total
vector<pair<int,int>> itemPts;
mt19937_64 rng(12345); bool estMode=false;
bool W3=false; // true when points fit in 3 words (word 3 is always 0)
inline int sharedK(const Key&x,const Key&y){ int r=__builtin_popcountll(x[0]&y[0])+__builtin_popcountll(x[1]&y[1])+__builtin_popcountll(x[2]&y[2]); if(!W3) r+=__builtin_popcountll(x[3]&y[3]); return r; }
inline int shared(int a,int b){ auto&x=omask[a]; auto&y=omask[b]; int r=__builtin_popcountll(x[0]&y[0])+__builtin_popcountll(x[1]&y[1])+__builtin_popcountll(x[2]&y[2]); if(!W3) r+=__builtin_popcountll(x[3]&y[3]); return r; }
void report(){ sols++; fprintf(fout,"SOL"); for(int o:forcedList) fprintf(fout," %d",o); for(int o:chosen) fprintf(fout," %d",o); fprintf(fout,"\n"); fflush(fout); }
Key chosenMask={0,0,0,0}; vector<Key> Um, NC, covP; vector<int> deg; int FAST=1, NSEL=3, QT=8; long long quick=0; vector<vector<int>> tightP; vector<vector<vector<Ent>>> tightL;
void applyLine(int o,bool add){ auto&mo=omask[o]; for(int x:opts[o].pts){ auto&c=covP[x]; if(add){ for(int w=0;w<4;w++) c[w]|=mo[w]; } else { for(int w=0;w<4;w++) c[w]&=~mo[w]; } } if(add) for(int w=0;w<4;w++) chosenMask[w]|=mo[w]; }
// returns estimated subtree size in estMode, else 0
double search(int depth){
  if(stopFlag) return 0;
  nodes++;
  if(!estMode && (nodes&0xFFFFF)==0){ fprintf(stderr,"  nodes %lld sols %lld depth %d\n",nodes,sols,depth); }
  int have=(int)forcedList.size()+(int)chosen.size();
  if(have==need){ if(!estMode) report(); if(maxsol && sols>=maxsol) stopFlag=true; return 1; }
  vector<Ent>&A=lists[depth]; int nA=A.size();
  if(nA<need-have) return 1;
  int best=-1,bs=INT_MAX;
  if(FAST && have>0){
    // items with at least one point on a chosen line. U[p] = union of alive options through p, deg[p] = their number.
    int cp[256], ncp=0; for(int w=0;w<4;w++){ u64 m=chosenMask[w]; while(m){ int p=(w<<6)+__builtin_ctzll(m); m&=m-1; cp[ncp++]=p; Um[p]={0,0,0,0}; deg[p]=0; } }
    for(const Ent&e_:A){ const Key&ma=e_.m; int a=e_.id; (void)a; __m256i va=_mm256_loadu_si256((const __m256i*)&ma); for(int w=0;w<4;w++){ u64 m=ma[w]&chosenMask[w]; while(m){ int p=(w<<6)+__builtin_ctzll(m); m&=m-1; __m256i*up=(__m256i*)&Um[p]; _mm256_storeu_si256(up,_mm256_or_si256(_mm256_loadu_si256(up),va)); deg[p]++; } } }
    double sc[4]={1e300,1e300,1e300,1e300}; int sp[4]={-1,-1,-1,-1}; bool dead=false;
    for(int z=0;z<ncp&&!dead;z++){ int p=cp[z]; int wsz=0; for(int w=0;w<4;w++){ u64 need_=NC[p][w]&~covP[p][w]; if(need_&~Um[p][w]){ dead=true; break; } wsz+=__builtin_popcountll(need_); }
      if(dead||wsz==0) continue; double v=(double)deg[p]/wsz; for(int y=0;y<NSEL;y++) if(v<sc[y]){ for(int x=NSEL-1;x>y;x--){ sc[x]=sc[x-1]; sp[x]=sp[x-1]; } sc[y]=v; sp[y]=p; break; } }
    if(dead) return 1;
    { // tight points (smallest deg/|W|) and the alive options through them: used for a cheap dead-child pre-test
      auto&tp=tightP[depth]; auto&tl=tightL[depth]; tp.clear(); tl.clear();
      if(QT>0){ double qs[16]; int qp[16]; int nq=0;
        for(int z=0;z<ncp;z++){ int p=cp[z]; int wsz=0; for(int w=0;w<4;w++) wsz+=__builtin_popcountll(NC[p][w]&~covP[p][w]); if(wsz==0) continue; double v=(double)deg[p]/wsz;
          int y=nq; if(nq<QT) nq++; else if(v>=qs[nq-1]) continue; else y=nq-1; while(y>0&&qs[y-1]>v){ qs[y]=qs[y-1]; qp[y]=qp[y-1]; y--; } qs[y]=v; qp[y]=p; }
        for(int y=0;y<nq;y++) tp.push_back(qp[y]);
        tl.assign(nq,vector<Ent>());
        for(const Ent&e_:A){ const Key&ma=e_.m; int a=e_.id; (void)a; for(int y=0;y<nq;y++){ int p=qp[y]; if((ma[p>>6]>>(p&63))&1) tl[y].push_back(e_); } } } }
    if(sp[0]>=0){
      static int c2[4][256]; for(int y=0;y<NSEL;y++) if(sp[y]>=0) memset(c2[y],0,sizeof(int)*NP);
      for(const Ent&e_:A){ const Key&ma=e_.m; int a=e_.id; (void)a; for(int y=0;y<NSEL;y++){ int p=sp[y]; if(p<0) break; if(!((ma[p>>6]>>(p&63))&1)) continue; for(int w=0;w<4;w++){ u64 m=ma[w]; while(m){ int q=(w<<6)+__builtin_ctzll(m); m&=m-1; c2[y][q]++; } } } }
      for(int y=0;y<NSEL;y++){ int p=sp[y]; if(p<0) break; for(int w=0;w<4;w++){ u64 m=NC[p][w]&~covP[p][w]; while(m){ int q=(w<<6)+__builtin_ctzll(m); m&=m-1; if(c2[y][q]<bs){ bs=c2[y][q]; best=pid[p][q]; } } } }
    }
  }
  if(best<0){
  memset(cnt.data(),0,sizeof(int)*nItems);
  for(const Ent&e_:A){ const unsigned short*it=&oitems[(size_t)e_.id*K]; for(int j=0;j<K;j++) cnt[it[j]]++; }
  for(int i=0;i<nItems;i++) if(!covered[i] && cnt[i]<bs){ bs=cnt[i]; best=i; if(bs==0) break; }
  }
  if(best<0){ fprintf(stderr,"internal: no uncovered item but incomplete\n"); exit(1); }
  if(bs==0) return 1;
  int p=itemPts[best].first, q=itemPts[best].second;
  vector<int> cand; cand.reserve(bs);
  for(const Ent&e_:A){ const Key&m=e_.m; if(((m[p>>6]>>(p&63))&1) && ((m[q>>6]>>(q&63))&1)) cand.push_back(e_.id); }
  if(lists.size()<=(size_t)depth+1) lists.emplace_back();
  double est=1; int pick=-1; if(estMode) pick=rng()%cand.size();
  for(int bi=0;bi<(int)cand.size();bi++){
    if(estMode && bi!=pick) continue;
    long long n0=nodes, s0=sols;
    if(depth==0 && fprog){ if(doneBr.count(bi)) continue; if(bi%brMod!=brOff){ allBr=false; continue; } }
    int o=cand[bi];
    if(FAST && have>0 && !tightP[depth].empty()){
      auto&mo=omask[o]; bool dead=false; auto&tp=tightP[depth]; auto&tl=tightL[depth];
      for(size_t y=0;y<tp.size()&&!dead;y++){ int p=tp[y]; if((mo[p>>6]>>(p&63))&1) continue; Key u={0,0,0,0};
        for(const Ent&e_:tl[y]) if(sharedK(e_.m,mo)==1){ const Key&ma=e_.m; u[0]|=ma[0]; u[1]|=ma[1]; u[2]|=ma[2]; u[3]|=ma[3]; }
        for(int w=0;w<4;w++) if(NC[p][w]&~covP[p][w]&~u[w]){ dead=true; break; } }
      if(dead){ nodes++; quick++; if(estMode) est+=cand.size(); if(depth==0 && fprog){ fprintf(fprog,"%d %lld %lld\n",bi,nodes-n0,sols-s0); fflush(fprog); } continue; }
    }
    vector<Ent>&B=lists[depth+1]; B.clear(); const Key mo_=omask[o];
    for(const Ent&e_:lists[depth]) if(sharedK(e_.m,mo_)==1) B.push_back(e_);
    const unsigned short*it=&oitems[(size_t)o*K]; for(int j=0;j<K;j++) covered[it[j]]=1;
    chosen.push_back(o);
    Key savedCM=chosenMask; applyLine(o,true);
    double r=search(depth+1);
    applyLine(o,false); chosenMask=savedCM;
    chosen.pop_back();
    for(int j=0;j<K;j++) covered[it[j]]=0;
    if(estMode) est+=cand.size()*r;
    if(stopFlag) break;
    if(depth==0 && fprog){ fprintf(fprog,"%d %lld %lld\n",bi,nodes-n0,sols-s0); fflush(fprog); }
  }
  return est;
}
int main(int argc,char**argv){
  if(argc<3){ fprintf(stderr,"usage\n"); return 1; }
  { FILE*f=fopen(argv[1],"r"); if(!f){perror("table");return 1;} if(fscanf(f,"%d",&N)!=1) return 1; M.assign(N,vector<int>(N)); for(auto&r:M) for(int&x:r) if(fscanf(f,"%d",&x)!=1) return 1; fclose(f); }
  string mode=argv[2];
  NP=N*N+3*N; if(NP>256){ fprintf(stderr,"too big\n"); return 1; }
  inv_.assign(N,0); for(int a=0;a<N;a++) for(int b=0;b<N;b++) if(M[a][b]==0) inv_[a]=b;
  enumBase();
  int nb=baseCols.size();
  // build options
  opts.reserve((size_t)nb*N*N);
  for(int bi=0;bi<nb;bi++){
    auto&col=baseCols[bi]; vector<char> us(N,0); for(int r=1;r<N;r++) us[M[r][col[r]]]=1; int ms=-1; for(int s=0;s<N;s++) if(!us[s]) ms=s;
    for(int a=0;a<N;a++) for(int b=0;b<N;b++){
      Opt o; for(int r=1;r<N;r++) o.pts.push_back(cellId(M[a][r], M[col[r]][b]));
      o.pts.push_back(N*N+a); o.pts.push_back(N*N+N+b); o.pts.push_back(N*N+2*N+M[M[a][ms]][b]);
      sort(o.pts.begin(),o.pts.end()); opts.push_back(o);
    }
  }
  int no=opts.size();
  fprintf(stderr,"N=%d base=%d options=%d\n",N,nb,no);
  // collinearity of points (on a common net line or side)
  auto coll=[&](int p,int q)->bool{
    if(p==q) return true;
    auto tri=[&](int x,int&r,int&c,int&s,int&side){ if(x<N*N){ r=x/N;c=x%N;s=M[r][c];side=-1;} else { int y=x-N*N; side=y/N; r=c=s=-1; if(side==0) r=y%N; else if(side==1) c=y%N; else s=y%N; } };
    int r1,c1,s1,d1,r2,c2,s2,d2; tri(p,r1,c1,s1,d1); tri(q,r2,c2,s2,d2);
    if(d1>=0&&d2>=0) return d1==d2;
    return (r1>=0&&r1==r2)||(c1>=0&&c1==c2)||(s1>=0&&s1==s2);
  };
  pid.assign(NP,vector<int>(NP,-1)); nItems=0;
  for(int p=0;p<NP;p++) for(int q=p+1;q<NP;q++) if(!coll(p,q)){ pid[p][q]=pid[q][p]=nItems++; }
  K=(N+2)*(N+1)/2;
  // sanity: options have no collinear pair
  for(auto&o:opts) for(size_t i=0;i<o.pts.size();i++) for(size_t j=i+1;j<o.pts.size();j++) if(pid[o.pts[i]][o.pts[j]]<0){ fprintf(stderr,"bad option\n"); return 1; }
  // orbits
  vector<int> orbRank(no,0); vector<int> rankRep; vector<int> rankSize;
  if(mode!="all"){
    unordered_map<Key,int,KH> idx; idx.reserve(no*2);
    for(int i=0;i<no;i++){ auto k=keyOf(opts[i].pts); if(idx.count(k)){ fprintf(stderr,"dup option\n"); return 1;} idx[k]=i; }
    vector<vector<int>> gens;
    auto addGen=[&](function<void(int,int,int,int&,int&,int&)> f){ // maps (r,c,s)->(r',c',s') ; side points follow coordinates
      vector<int> g(NP);
      for(int r=0;r<N;r++) for(int c=0;c<N;c++){ int s=M[r][c],r2,c2,s2; f(r,c,s,r2,c2,s2); if(M[r2][c2]!=s2){ fprintf(stderr,"gen not autoparatopism\n"); exit(1);} g[cellId(r,c)]=cellId(r2,c2);
        // side maps: determine which output coord depends on r: test by images
      }
      // side points: P_r (row r) -> image of the line "row r". Determine by where cell set of row r goes.
      for(int t=0;t<3;t++) for(int v=0;v<N;v++){
        // find two cells on this line
        int x1=-1,x2=-1; for(int r=0;r<N&&x2<0;r++) for(int c=0;c<N&&x2<0;c++){ int s=M[r][c]; int val=(t==0?r:(t==1?c:s)); if(val==v){ if(x1<0) x1=cellId(r,c); else x2=cellId(r,c);} }
        int y1=g[x1], y2=g[x2]; int ra=y1/N, ca=y1%N, sa=M[ra][ca], rb=y2/N, cb=y2%N, sb=M[rb][cb];
        int img; if(ra==rb) img=N*N+ra; else if(ca==cb) img=N*N+N+ca; else if(sa==sb) img=N*N+2*N+sa; else { fprintf(stderr,"gen not line preserving\n"); exit(1);}
        g[N*N+t*N+v]=img;
      }
      gens.push_back(g);
    };
    for(int a=1;a<N;a++){ addGen([&,a](int r,int c,int s,int&r2,int&c2,int&s2){ r2=M[a][r]; c2=c; s2=M[a][s]; });
                         addGen([&,a](int r,int c,int s,int&r2,int&c2,int&s2){ r2=r; c2=M[c][a]; s2=M[s][a]; }); }
    addGen([&](int r,int c,int s,int&r2,int&c2,int&s2){ r2=inv_[c]; c2=inv_[r]; s2=inv_[s]; });
    addGen([&](int r,int c,int s,int&r2,int&c2,int&s2){ r2=s; c2=inv_[c]; s2=r; });
    // automorphisms: brute force over images of a generating set
    { vector<int> gs; // greedy generating set
      vector<char> in(N,0); in[0]=1; int cnt=1;
      auto close=[&](){ bool ch=true; while(ch){ ch=false; for(int a=0;a<N;a++) if(in[a]) for(int b=0;b<N;b++) if(in[b]&&!in[M[a][b]]){ in[M[a][b]]=1; cnt++; ch=true; } } };
      for(int a=1;a<N&&cnt<N;a++) if(!in[a]){ gs.push_back(a); in[a]=1; cnt++; close(); }
      int k=gs.size(); vector<int> img(k,0); int nAut=0;
      function<void(int)> rec=[&](int d){
        if(d==k){ // extend
          vector<int> phi(N,-1); phi[0]=0; for(int i=0;i<k;i++){ if(phi[gs[i]]>=0&&phi[gs[i]]!=img[i]) return; phi[gs[i]]=img[i]; }
          bool ch=true; while(ch){ ch=false; for(int a=0;a<N;a++) if(phi[a]>=0) for(int b=0;b<N;b++) if(phi[b]>=0){ int ab=M[a][b], v=M[phi[a]][phi[b]]; if(phi[ab]<0){ phi[ab]=v; ch=true; } else if(phi[ab]!=v) return; } }
          vector<char> seen(N,0); for(int a=0;a<N;a++){ if(phi[a]<0||seen[phi[a]]) return; seen[phi[a]]=1; }
          nAut++; addGen([&,phi](int r,int c,int s,int&r2,int&c2,int&s2){ r2=phi[r]; c2=phi[c]; s2=phi[s]; });
          return; }
        for(int v=1;v<N;v++){ img[d]=v; rec(d+1); }
      }; rec(0);
      fprintf(stderr,"|Aut G|=%d gens=%d\n",nAut,(int)gens.size());
    }
    vector<int> uf(no); iota(uf.begin(),uf.end(),0);
    function<int(int)> find=[&](int x){ while(uf[x]!=x){ uf[x]=uf[uf[x]]; x=uf[x]; } return x; };
    vector<int> tmp;
    for(auto&g:gens) for(int i=0;i<no;i++){ tmp.clear(); for(int x:opts[i].pts) tmp.push_back(g[x]); auto it=idx.find(keyOf(tmp)); if(it==idx.end()){ fprintf(stderr,"image not an option\n"); return 1; } int a=find(i), b=find(it->second); if(a!=b){ if(a<b) uf[b]=a; else uf[a]=b; } }
    map<int,int> sz; for(int i=0;i<no;i++) sz[find(i)]++;
    vector<pair<int,int>> ord; for(auto&kv:sz) ord.push_back({-kv.second,kv.first}); sort(ord.begin(),ord.end());
    map<int,int> rk; for(size_t i=0;i<ord.size();i++){ rk[ord[i].second]=i; rankRep.push_back(ord[i].second); rankSize.push_back(-ord[i].first); }
    for(int i=0;i<no;i++) orbRank[i]=rk[find(i)];
    fprintf(stderr,"orbits=%d\n",(int)ord.size());
    if(mode=="orbits"){ for(size_t i=0;i<ord.size();i++) printf("%d %d %d\n",(int)i,rankSize[i],rankRep[i]); return 0; }
  }
  int kcase=-1; const char* outname;
  if(mode=="all"){ outname=argv[3]; if(argc>4) maxsol=atoll(argv[4]); }
  else if(mode=="case"){ kcase=atoi(argv[3]); outname=argv[4]; if(argc>5) maxsol=atoll(argv[5]); if(kcase>=(int)rankRep.size()){ fprintf(stderr,"no such case\n"); return 1; } }
  else return 1;
  need=N*N; itemPts.resize(nItems); for(int p=0;p<NP;p++) for(int q=p+1;q<NP;q++) if(pid[p][q]>=0) itemPts[pid[p][q]]={p,q};
  if(nItems>65535){ fprintf(stderr,"too many items\n"); return 1; }
  omask.resize(no); oitems.resize((size_t)no*K);
  for(int i=0;i<no;i++){ omask[i]=keyOf(opts[i].pts); auto&p=opts[i].pts; int j=0; for(size_t a=0;a<p.size();a++) for(size_t b=a+1;b<p.size();b++) oitems[(size_t)i*K+j++]=pid[p[a]][p[b]]; }
  covered.assign(nItems,0); cnt.assign(nItems,0); lists.resize(N*N+3);
  int forced=-1;
  Um.assign(NP,Key{0,0,0,0}); covP.assign(NP,Key{0,0,0,0}); NC.assign(NP,Key{0,0,0,0}); deg.assign(NP,0);
  for(int p=0;p<NP;p++) for(int q=0;q<NP;q++) if(pid[p][q]>=0) NC[p][q>>6]|=1ULL<<(q&63);
  if(getenv("FAST")) FAST=atoi(getenv("FAST")); if(getenv("NSEL")) NSEL=atoi(getenv("NSEL")); if(getenv("QT")) QT=min(16,atoi(getenv("QT"))); tightP.resize(N*N+3); W3=(NP<=192); if(getenv("QT")==0) QT=4; tightL.resize(N*N+3);
  if(kcase>=0){
    forced=rankRep[kcase]; forcedList.push_back(forced); applyLine(forced,true);
    for(int j=0;j<K;j++) covered[oitems[(size_t)forced*K+j]]=1;
    for(int i=0;i<no;i++) if(orbRank[i]>=kcase && i!=forced && shared(i,forced)==1) lists[0].push_back(Ent{omask[i],i});
  } else { for(int i=0;i<no;i++) lists[0].push_back(Ent{omask[i],i}); }
  int rows0=lists[0].size();
  fprintf(stderr,"case %d forced %d rows %d items %d\n",kcase,forced,rows0,nItems);
  if(getenv("DUMP")){ FILE*f=fopen(getenv("DUMP"),"w"); fprintf(f,"%d %d %d\n",rows0,nItems,K); for(int i=0;i<nItems;i++) fprintf(f,"%d ",(int)covered[i]); fprintf(f,"\n"); for(const Ent&e_:lists[0]){ int a=e_.id; fprintf(f,"%d",a); for(int j=0;j<K;j++) fprintf(f," %d",(int)oitems[(size_t)a*K+j]); fprintf(f,"\n"); } fclose(f); return 0; }
  if(getenv("EST")){ estMode=true; int np=atoi(getenv("EST")); double sum=0,sq=0; clock_t t0=clock(); for(int i=0;i<np;i++){ double v=search(0); sum+=v; sq+=v*v; } double m=sum/np; printf("case %d rows %d est nodes %.3g +- %.2g  (%d probes, %.1f s, %lld visited)\n",kcase,rows0,m,sqrt((sq/np-m*m)/np),np,double(clock()-t0)/CLOCKS_PER_SEC,nodes); return 0; }
  fout=fopen(outname,"a");
  if(kcase>=0){ string pn=string(outname)+".prog"; FILE*f=fopen(pn.c_str(),"r"); if(f){ int b; long long a,c2; while(fscanf(f,"%d %lld %lld",&b,&a,&c2)==3){ doneBr.insert(b); accN+=a; accS+=c2; } fclose(f);} fprog=fopen(pn.c_str(),"a"); if(argc>7){ brOff=atoi(argv[6]); brMod=atoi(argv[7]); } }
  clock_t t0=clock();
  search(0);
  if(fprog){ fclose(fprog); if(!allBr||stopFlag){ fprintf(stderr,"partial: this run nodes %lld sols %lld\n",nodes,sols); fclose(fout); return 0; } nodes+=accN; sols+=accS; }
  double sec=double(clock()-t0)/CLOCKS_PER_SEC;
  fprintf(fout,"DONE case %d orbsize %d rows %d nodes %lld sols %lld%s sec %.1f\n",kcase,kcase>=0?rankSize[kcase]:0,rows0,nodes,sols,stopFlag?" (stopped at maxsol)":"",sec); fclose(fout);
  fprintf(stderr,"DONE case %d nodes %lld sols %lld sec %.1f quick %lld\n",kcase,nodes,sols,sec,quick);
  return 0;
}
