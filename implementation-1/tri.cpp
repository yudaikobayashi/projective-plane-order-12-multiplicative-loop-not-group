// tri.cpp - triangle net: planes of order N+1 whose "triangle 3-net" (points off a triangle ABC,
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
// DLX
vector<int> U,D,Cc; vector<int> Sz, HL, HR; int K, nItems, root;
long long nodes=0, sols=0, maxsol=0; vector<int> chosen; vector<int> rowOpt; FILE* fout;
int rowsBase;
inline void coverCol(int c){
  HR[HL[c]]=HR[c]; HL[HR[c]]=HL[c];
  for(int i=D[c]; i!=c; i=D[i]){
    int st=rowsBase+((i-rowsBase)/K)*K;
    for(int j=st;j<st+K;j++) if(j!=i){ U[D[j]]=U[j]; D[U[j]]=D[j]; Sz[Cc[j]]--; }
  }
}
inline void uncoverCol(int c){
  for(int i=U[c]; i!=c; i=U[i]){
    int st=rowsBase+((i-rowsBase)/K)*K;
    for(int j=st+K-1;j>=st;j--) if(j!=i){ Sz[Cc[j]]++; U[D[j]]=j; D[U[j]]=j; }
  }
  HR[HL[c]]=c; HL[HR[c]]=c;
}
vector<int> forcedList;
void report(){
  sols++;
  fprintf(fout,"SOL"); for(int o:forcedList) fprintf(fout," %d",o); for(int o:chosen) fprintf(fout," %d",o); fprintf(fout,"\n"); fflush(fout);
}
bool stopFlag=false; int depth_=0; set<int> doneBr; FILE* fprog=0; int brMod=1, brOff=0; long long accN=0, accS=0; bool allBr=true;
void search(){
  if(stopFlag) return;
  nodes++;
  if((nodes&0xFFFF)==0){ fprintf(stderr,"  nodes %lld sols %lld depth %d\n",nodes,sols,depth_); }
  if(HR[root]==root){ report(); if(maxsol && sols>=maxsol) stopFlag=true; return; }
  int best=-1, bs=INT_MAX;
  for(int c=HR[root]; c!=root; c=HR[c]){ if(Sz[c]<bs){ bs=Sz[c]; best=c; if(bs<=1) break; } }
  if(bs==0) return;
  int c=best; coverCol(c); int bi=-1;
  for(int i=D[c]; i!=c; i=D[i]){
    bi++;
    long long n0=nodes, s0=sols;
    if(depth_==0 && fprog){ if(doneBr.count(bi)) continue; if(bi%brMod!=brOff){ allBr=false; continue; } }
    int st=rowsBase+((i-rowsBase)/K)*K;
    chosen.push_back(rowOpt[(i-rowsBase)/K]);
    for(int j=st;j<st+K;j++) if(j!=i) coverCol(Cc[j]);
    depth_++; search(); depth_--;
    for(int j=st+K-1;j>=st;j--) if(j!=i) uncoverCol(Cc[j]);
    chosen.pop_back();
    if(stopFlag) break;
    if(depth_==0 && fprog){ fprintf(fprog,"%d %lld %lld\n",bi,nodes-n0,sols-s0); fflush(fprog); }
  }
  uncoverCol(c);
}
mt19937_64 rng(12345);
double probe(){ // returns estimated number of nodes in subtree
  if(HR[root]==root) return 1;
  int best=-1, bs=INT_MAX;
  for(int c=HR[root]; c!=root; c=HR[c]){ if(Sz[c]<bs){ bs=Sz[c]; best=c; if(bs<=1) break; } }
  if(bs==0) return 1;
  int c=best; coverCol(c); int pick=rng()%bs; int i=D[c]; while(pick--) i=D[i];
  int st=rowsBase+((i-rowsBase)/K)*K;
  for(int j=st;j<st+K;j++) if(j!=i) coverCol(Cc[j]);
  double r=1+bs*probe();
  for(int j=st+K-1;j>=st;j--) if(j!=i) uncoverCol(Cc[j]);
  uncoverCol(c); return r;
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
  vector<vector<int>> pid(NP,vector<int>(NP,-1)); nItems=0;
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
  fout=fopen(outname,"a");
  // select rows
  vector<char> itemCovered(nItems,0); vector<int> rows; int forced=-1;
  if(kcase>=0){
    forced=rankRep[kcase]; forcedList.push_back(forced);
    auto&fp=opts[forced].pts; vector<char> inF(NP,0); for(int x:fp) inF[x]=1;
    for(size_t i=0;i<fp.size();i++) for(size_t j=i+1;j<fp.size();j++) itemCovered[pid[fp[i]][fp[j]]]=1;
    for(int i=0;i<no;i++) if(orbRank[i]>=kcase && i!=forced){ int sh=0; for(int x:opts[i].pts) sh+=inF[x]; if(sh==1) rows.push_back(i); }
  } else { rows.resize(no); iota(rows.begin(),rows.end(),0); }
  // build DLX
  vector<int> itemCol(nItems,-1); int nc=0; for(int i=0;i<nItems;i++) if(!itemCovered[i]) itemCol[i]=nc++;
  root=nc; rowsBase=nc+1; size_t tot=(size_t)rowsBase+(size_t)rows.size()*K;
  if(tot>2000000000ULL){ fprintf(stderr,"too many nodes\n"); return 1; }
  U.resize(tot); D.resize(tot); Cc.resize(tot); Sz.assign(nc+1,0); HL.resize(nc+1); HR.resize(nc+1);
  for(int c=0;c<=nc;c++){ U[c]=D[c]=c; HL[c]=(c+nc)%(nc+1); HR[c]=(c+1)%(nc+1); }
  rowOpt=rows;
  for(size_t ri=0;ri<rows.size();ri++){
    auto&p=opts[rows[ri]].pts; int j=rowsBase+ri*K;
    for(size_t a=0;a<p.size();a++) for(size_t b=a+1;b<p.size();b++){ int c=itemCol[pid[p[a]][p[b]]]; if(c<0){ fprintf(stderr,"internal\n"); return 1;} Cc[j]=c; U[j]=U[c]; D[j]=c; D[U[c]]=j; U[c]=j; Sz[c]++; j++; }
  }
  fprintf(stderr,"case %d forced %d rows %d cols %d\n",kcase,forced,(int)rows.size(),nc);
  if(kcase>=0){ string pn=string(outname)+".prog"; FILE*f=fopen(pn.c_str(),"r"); if(f){ int b; long long a,c2; while(fscanf(f,"%d %lld %lld",&b,&a,&c2)==3){ doneBr.insert(b); accN+=a; accS+=c2; } fclose(f);} fprog=fopen(pn.c_str(),"a"); if(argc>7){ brOff=atoi(argv[6]); brMod=atoi(argv[7]); } }
  if(getenv("EST")){ int np=atoi(getenv("EST")); double sum=0,sq=0; clock_t t0=clock(); for(int i=0;i<np;i++){ double v=probe(); sum+=v; sq+=v*v; } double m=sum/np; printf("case %d rows %d est nodes %.3g +- %.2g  (%d probes, %.1f s)\n",kcase,(int)rows.size(),m,sqrt((sq/np-m*m)/np),np,double(clock()-t0)/CLOCKS_PER_SEC); return 0; }
  clock_t t0=clock();
  search();
  if(fprog){ fclose(fprog); if(!allBr||stopFlag){ fprintf(stderr,"partial: this run nodes %lld sols %lld\n",nodes,sols); fclose(fout); return 0; } nodes+=accN; sols+=accS; }
  double sec=double(clock()-t0)/CLOCKS_PER_SEC;
  fprintf(fout,"DONE case %d orbsize %d rows %d nodes %lld sols %lld%s sec %.1f\n",kcase,kcase>=0?rankSize[kcase]:0,(int)rows.size(),nodes,sols,stopFlag?" (stopped at maxsol)":"",sec); fclose(fout);
  fprintf(stderr,"DONE case %d nodes %lld sols %lld sec %.1f\n",kcase,nodes,sols,sec);
  return 0;
}
