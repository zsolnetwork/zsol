// Kernels of the wide prover. Control flow and transcript are in wide.rs.

#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <stdio.h>
#include <immintrin.h>
typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8; typedef __m512i V;
#ifndef NSLOT
#define NSLOT 106
#endif
#define NIO (NSLOT-84)
_Static_assert(NSLOT&7,"room for the index word");
static inline __m128i cl(u64 a,u64 b){return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);}
static inline u64 kred2(u64 lo,u64 hi){u64 t=hi^(hi>>60)^(hi>>61)^(hi>>63);return lo^t^(t<<1)^(t<<3)^(t<<4);}
static inline u64 kred(__m128i p){return kred2(_mm_cvtsi128_si64(p),_mm_extract_epi64(p,1));}
static inline u64 kmul(u64 a,u64 b){return kred(cl(a,b));}
static inline u64 kpow(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=kmul(r,a);a=kmul(a,a);e>>=1;}return r;}
typedef struct{u64 w[3];}F;

static const F F0={{0,0,0}},F1={{1,0,0}};
static inline F fadd(F a,F b){return (F){{a.w[0]^b.w[0],a.w[1]^b.w[1],a.w[2]^b.w[2]}};}
static inline F fk(u64 k){return (F){{k,0,0}};}
static inline F fmulk(F a,u64 k){return (F){{kmul(a.w[0],k),kmul(a.w[1],k),kmul(a.w[2],k)}};}
static inline F fmul(F a,F b){
 __m128i p0=cl(a.w[0],b.w[0]),p1=cl(a.w[1],b.w[1]),p2=cl(a.w[2],b.w[2]);
 __m128i p01=cl(a.w[0]^a.w[1],b.w[0]^b.w[1]),p02=cl(a.w[0]^a.w[2],b.w[0]^b.w[2]),p12=cl(a.w[1]^a.w[2],b.w[1]^b.w[2]);
 __m128i c1=p01^p0^p1,c2=p02^p0^p2^p1,c3=p12^p1^p2; // c0=p0,c4=p2; y^3=y+1,y^4=y^2+y
 return (F){{kred(p0^c3),kred(c1^c3^p2),kred(c2^p2)}};}
static inline F fsq(F a){return fmul(a,a);}
static inline F ffrob(F a,int j){j=((j%192)+192)%192;while(j--)a=fsq(a);return a;} // a^(2^j), j may be negative
static inline F finv(F a){F r=F1,s=a;for(int i=1;i<192;i++){s=fsq(s);r=fmul(r,s);}return r;}
// Cantor basis in K: cb[0]=1, cb[i]^2+cb[i]=cb[i-1]
static u64 cb[64];
static inline u64 wpt(u64 x){u64 r=0;for(int i=0;x;i++,x>>=1)if(x&1)r^=cb[i];return r;}
static const u64 TB[8]={0x1ULL,0x19c9369f278adc02ULL,0xa181e7d66f5ff794ULL,0x447175c8e9f2810bULL,0xb973d466f5c9d0caULL,0xae236c08223dadc3ULL,0x5e84abe913b0fb5eULL,0x1a9c05699898468fULL},RV[4]={0xa181e7d66f5ff795ULL,0xb973d466f5c9d0caULL,0x5eed70a1716ac784ULL,0x461f4311ebfce0daULL},KB[4]={0xe7f77f8fe6792b94ULL,0xe998ef1f07ea10aULL,0xf0a7c7e1318d569cULL,0x447175c8e9f2810aULL},THETA[4]={0xb78381df676d4d1bULL,0xfd6b7ae67ee16d1bULL,0xb91a0f2e9713ec10ULL,0xb91a0f2e9713ec11ULL},CB7=0xb5846c4e07b91010ULL;
#define X3(a,b,c) _mm512_ternarylogic_epi64(a,b,c,0x96)
#define H2(p,q) _mm512_inserti64x4(_mm512_castsi256_si512(*(const __m256i*)(p)),*(const __m256i*)(q),1)
#define SL(a,b) _mm512_shuffle_i64x2(a,b,0x44)
#define SH(a,b) _mm512_shuffle_i64x2(a,b,0xee)
#include <sys/mman.h>
typedef __m128i X;
#define TRP(t,s) (TR+(size_t)(t)*(NSLOT*512+8)+(s)*512)
static void*big(size_t n){void*p=mmap(0,n,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);if(p==MAP_FAILED){perror("mmap");exit(2);}madvise(p,n,MADV_HUGEPAGE);memset(p,0,n);return p;}
static const u32 IV[4]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A};
static int SCH[7][16]; static V MI[14][2]; static __mmask16 MK[14][2]; static V IVV;
#define LFM _mm512_set4_epi32(255,255,-1,-1)
static void sched(void){static const u8 P[16]={2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};
 for(int i=0;i<16;i++)SCH[0][i]=i;for(int r=1;r<7;r++)for(int i=0;i<16;i++)SCH[r][i]=SCH[r-1][P[i]];
 for(int h=0;h<14;h++)for(int y=0;y<2;y++){u32 ix[16];int mk=0;for(int l=0;l<16;l++){int w=SCH[h/2][(h&1)*8+2*(l&3)+y];ix[l]=(l&12)+(w&3)+((w>>2&1)<<4);if(w>>3)mk|=1<<l;}MI[h][y]=_mm512_loadu_si512(ix);MK[h][y]=mk;}
 IVV=_mm512_broadcast_i32x4(_mm_loadu_si128((X*)IV));}
#define GETM(m,ix,mk) _mm512_mask_blend_epi32(mk,_mm512_permutex2var_epi32(m[0],ix,m[1]),_mm512_permutex2var_epi32(m[2],ix,m[3]))
#define ROR _mm512_ror_epi32
#define DIAG(h) if(h&1){B=_mm512_shuffle_epi32(B,0x93);C=_mm512_shuffle_epi32(C,0x4e);D=_mm512_shuffle_epi32(D,0x39);}else{B=_mm512_shuffle_epi32(B,0x39);C=_mm512_shuffle_epi32(C,0x4e);D=_mm512_shuffle_epi32(D,0x93);}
#define HALF(ADD) ADD(0,A,B) ADD(1,A,mx) D=ROR(D^A,16); ADD(2,C,D) B=ROR(B^C,12); ADD(3,A,B) ADD(4,A,my) D=ROR(D^A,8); ADD(5,C,D) B=ROR(B^C,7);
// slots: 0..83 carries, 84..87 msg, 88,89 cv, 90 tlf, 92,93 cur, 94,95 out, 91,96 second half of the output, 97..105 aux.
#ifndef __VPCLMULQDQ__
#error "needs VPCLMULQDQ"
#endif
#define CZ _mm512_clmulepi64_epi128
typedef struct{int lt; u64 r[8][20]; F u[8],tau[4],rho[8]; u64 kg[8][16][2];}Wt;
typedef struct{V acc[384*16],e[24*273],s[32*273],sd[32*129],ab[6][72],om[16][72],w[NSLOT*65],nb[9216+64],nc[8192+64],hm[256*25],hs[256*8],tv[256*12];u64 tw[4096],pq[2][16][3][72];}Scr;
typedef struct{u64 nt[8][3][32][144],cm[128][24],kt[8][256],ki[8][2];V*tr,*cw,*tf;int Tn,cap,d,t;Wt w;F lc[8][8],mj[8][1024],m[3072];}Job;
static __thread Scr*Zt;
static Scr*scr(void){if(!Zt)Zt=(Scr*)(((size_t)big(sizeof(Scr)+(4<<20))+(1<<21)-1)>>21<<21);return Zt;}
#define OM Z->om
#define PQ Z->pq
#define NT J->nt
#define LC J->lc
#define ONE(x) _mm512_srai_epi32(_mm512_slli_epi32(_mm512_shuffle_epi32(x,255),7),31)
static void eqk(u64*o,const u64*r,int n){o[0]=1;for(int i=0;i<n;i++)for(int j=(1<<i)-1;j>=0;j--){u64 t=kmul(o[j],r[i]);o[j+(1<<i)]=t;o[j]^=t;}}
static void eqf(F*o,const F*r,int n){o[0]=F1;for(int i=0;i<n;i++)for(int j=(1<<i)-1;j>=0;j--){F t=fmul(o[j],r[i]);o[j+(1<<i)]=t;o[j]=fadd(o[j],t);}}
void wk_draw(Job*J,int lt,const u64*o,const F*s_){Wt*w=&J->w;F s=*s_;w->lt=lt;
 for(int B=0;B<8;B++){u64 x=o[B];for(int i=0;i<6+lt;i++){w->r[B][i]=x;x=kmul(x,x);}}
 F p[13];p[0]=s;for(int i=1;i<13;i++)p[i]=fsq(p[i-1]); eqf(w->u,p,3);eqf(w->tau,p+3,2);memcpy(w->rho,p+5,8*24);
 for(int B=0;B<8;B++){u64 g[16];eqk(g,w->r[B]+2,4);for(int i=0;i<16;i++){w->kg[B][i][1]=kmul(g[i],w->r[B][0]);w->kg[B][i][0]=g[i]^w->kg[B][i][1];}}}
static void fft(F*a,int n,u64 off,int inv){int N=1<<n;for(int jj=0;jj<n;jj++){int j=inv?jj:n-1-jj,s=1<<j;for(int p=0;p<N;p+=2*s){u64 w=wpt((off+p)>>j);
  for(int i=p;i<p+s;i++){if(inv){a[i+s]=fadd(a[i+s],a[i]);a[i]=fadd(a[i],fmulk(a[i+s],w));}else{a[i]=fadd(a[i],fmulk(a[i+s],w));a[i+s]=fadd(a[i+s],a[i]);}}}}}
static void ext3(F*o){memcpy(o+256,o,6144);fft(o+256,8,0,1);memcpy(o+512,o+256,6144);fft(o+256,8,256,0);fft(o+512,8,512,0);}
static F cj(const F*tau){F c=F0;for(int i=0;i<4;i++)c=fadd(c,fmulk(tau[i],THETA[i]));return c;}
static void lag(F z,F*L){F s=z;for(int i=0;i<8;i++)s=fadd(fsq(s),s);F pre[256],a=F1;for(int d=0;d<256;d++){pre[d]=a;a=fmul(a,fadd(z,fk(wpt(d))));}
 a=finv(a);for(int d=255;d>=0;d--){L[d]=fmul(s,fmul(a,pre[d]));a=fmul(a,fadd(z,fk(wpt(d))));}}
// G[j]=gam^j c_j omega^(j)(z)
static void conjw(const F*tau0,const F*rho0,F gam,const F*L,F*G){F tau[4],rho[8],g=F1,t[256];memcpy(tau,tau0,96);memcpy(rho,rho0,192);
 for(int j=0;j<8;j++){memcpy(t,L,sizeof t);for(int b=7;b>=0;b--)for(int i=0;i<1<<b;i++)t[i]=fadd(t[i],fmul(rho[b],fadd(t[i],t[i+(1<<b)])));
  G[j]=fmul(fmul(g,cj(tau)),t[0]);g=fmul(g,gam);for(int i=0;i<4;i++)tau[i]=fsq(tau[i]);for(int i=0;i<8;i++)rho[i]=fsq(rho[i]);}}
static F acf(const X*p){X u=p[0]^p[5];return (F){{kred(u^p[1]^p[2]),kred(u^p[3]),kred(p[4]^p[0]^p[1])}};}
static inline V zred(V e,V o){V lo=_mm512_unpacklo_epi64(e,o),hi=_mm512_unpackhi_epi64(e,o),u=X3(hi,_mm512_srli_epi64(hi,60),_mm512_srli_epi64(hi,61));return X3(X3(lo,u,_mm512_add_epi64(u,u)),_mm512_slli_epi64(u,3),_mm512_slli_epi64(u,4));}
static inline __attribute__((always_inline)) void zmul(V*a,V*b,V*c,V x,V y,V z,V xy,V xz,V yz){V p=*a,q=*b,r=*c,pq=p^q,pr=p^r,qr=q^r,e0,e1,e2,o0,o1,o2;
#define ZH(m,r0,r1,r2) {V p0=CZ(p,x,m),p1=CZ(q,y,m),u=p0^CZ(qr,yz,m);r0=X3(u,p1,CZ(r,z,m));r1=u^CZ(pq,xy,m);r2=X3(p0,p1,CZ(pr,xz,m));}
 ZH(0,e0,e1,e2)ZH(17,o0,o1,o2)*a=zred(e0,o0);*b=zred(e1,o1);*c=zred(e2,o2);}
static __thread X MA[3][6];
// pt 0: lo ; 1: lo+hi (leading) ; 2: lo+y(lo+hi)
static inline __attribute__((always_inline)) void ptv(int s,int pt,const V*l,const V*h,V*a,V*b,V*c){V l0=l[0],l1=l[s],l2=l[2*s];if(pt==0){*a=l0;*b=l1;*c=l2;return;}
 V d0=l0^h[0],d1=l1^h[s],d2=l2^h[2*s];if(pt==1){*a=d0;*b=d1;*c=d2;}else{*a=l0^d2;*b=X3(l1,d0,d2);*c=l2^d1;}}
// the cubic (a*b+c)*w at 0,inf,y
static inline __attribute__((always_inline)) void vm_(const u64*a0,const u64*a1,const u64*b0,const u64*b1,const u64*c0,const u64*c1,const u64*w0,const u64*w1,int n,int s){
 _Pragma("GCC unroll 3")for(int pt=0;pt<3;pt++){V s0={0},s1={0},s2={0},s3={0},s4={0},s5={0};for(int i=0;i<n/8;i++){V p,q,r,x,y,z;ptv(s,pt,(V*)a0+i,(V*)a1+i,&p,&q,&r);
   ptv(s,pt,(V*)b0+i,(V*)b1+i,&x,&y,&z);zmul(&p,&q,&r,x,y,z,x^y,x^z,y^z);if(pt!=1){ptv(s,pt,(V*)c0+i,(V*)c1+i,&x,&y,&z);p^=x;q^=y;r^=z;}
   ptv(s,pt,(V*)w0+i,(V*)w1+i,&x,&y,&z);
#define ZD(t,a,b) {V u=a,v=b;t=X3(t,CZ(u,v,0),CZ(u,v,17));}
   ZD(s0,p,x)ZD(s1,q,y)ZD(s2,r,z)ZD(s3,p^q,x^y)ZD(s4,p^r,x^z)ZD(s5,q^r,y^z)}
  V s_[6]={s0,s1,s2,s3,s4,s5};for(int k=0;k<6;k++){X*t=(X*)(s_+k);MA[pt][k]^=t[0]^t[1]^t[2]^t[3];}}
}
typedef const void*CP;
static __attribute__((noinline)) void vmsg(CP a0,CP a1,CP b0,CP b1,CP c0,CP c1,CP w0,CP w1){vm_(a0,a1,b0,b1,c0,c1,w0,w1,192,24);}
static u64 XS[144][8];
static void mknt(Job*J){for(int B=0;B<8;B++){F T[144];for(int s=0;s<144;s++){X a={0},b={0},c={0};for(int j=0;j<8;j++){a^=cl(LC[B][j].w[0],XS[s][j]);b^=cl(LC[B][j].w[1],XS[s][j]);c^=cl(LC[B][j].w[2],XS[s][j]);}T[s]=(F){{kred(a),kred(b),kred(c)}};}
  for(int l=0;l<3;l++)for(int n=1;n<16;n++){int m=__builtin_ctz(n);for(int s=0;s<140;s++)NT[B][l][n][s]=NT[B][l][n&(n-1)][s]^T[s+m].w[l];memcpy(NT[B][l][16+n],NT[B][l][n]+4,136*8);}}}
static void lcinit(Job*J,const Wt*w,const F*G){for(int B=0;B<8;B++){F u=w->u[B];for(int j=0;j<8;j++){LC[B][j]=fmul(G[j],u);u=fsq(u);}}}
static void lcbind(Job*J,const Wt*w,int var,F x){for(int B=0;B<8;B++){u64 r=w->r[B][var];for(int j=0;j<8;j++){LC[B][j]=fmul(LC[B][j],fadd(x,fk(1^r)));r=kmul(r,r);}}}
#define UN _Pragma("clang loop unroll(full)")
#define AD(x,y) x=fadd(x,y)
#define CF(t,g) (J->tf+((size_t)(t)*NSLOT+(g))*96)
static u8 ROW[NSLOT],SLT[NSLOT]; // committed row of a slot, and back
static void ntt_init(void),skip_init(u64);
int wk_init(const u64*c,u64*k){memcpy(cb,c,512);ntt_init();sched();for(int s=0;s<144;s++){u64 x=kpow(2,s);for(int j=0;j<8;j++){XS[s][j]=x;x=kmul(x,x);}}
 for(int s=0;s<NSLOT;s++)ROW[s]=s==83?94:s==90?83:s==91?95:s>91&&s<96?s-2:s,SLT[ROW[s]]=s;memcpy(k,RV,32);memcpy(k+4,THETA,32);return cb[7]==CB7?NSLOT:0;}
Job*wk_new(int Tn,int d,int t){Job*J=big(sizeof(Job));J->d=d;J->t=t;J->tr=big(((size_t)Tn*NSLOT+16)*32768);J->cw=big((size_t)(t+8)*NSLOT*8<<d);J->tf=big((size_t)(Tn+1)*NSLOT*6144);J->Tn=J->cap=Tn;return J;}
void wk_used(Job*J,int n){J->Tn=n;} // tiles from n on are zero
// w: words 166.. of the blocks below tb, then copy by copy
void wk_trace(Job*J,int t,const u64*w_,int kb,int tb,long flip){V*TR=J->tr,*W=scr()->w,*b=TRP(t,0);long per=(long)J->cap*2048-tb>>kb,st=2*NSLOT-166;
 for(int p=0;p<512;p++){V*w=W+(p&63);long bl=2048L*t+4*p;const X*q=(const X*)(w_+(bl<tb?bl:tb+(bl&((1<<kb)-1))*per+(bl-tb>>kb))*st);long o=(bl<tb?1:per)*st/2;
  for(int i=0;i<4;i++)for(int l=0;l<6;l++)_mm_prefetch((char*)(q+i*o+st/2)+64*l,_MM_HINT_T1);
  for(int s=84;s<NSLOT;s++){const X*x=q+ROW[s]-83;w[s*65]=_mm512_inserti64x4(_mm512_castsi256_si512(_mm256_loadu2_m128i(x+o,x)),_mm256_loadu2_m128i(x+3*o,x+2*o),1);}
  V m[4]={w[84*65],w[85*65],w[86*65],w[87*65]},A=w[88*65],B=w[89*65],C=IVV&ONE(w[90*65]),D=w[90*65]&LFM;V*u=w;
  for(int h=0;h<14;h++){V mx=GETM(m,MI[h][0],MK[h][0]),my=GETM(m,MI[h][1],MK[h][1]);
#define WADD(j,x,y) {V s=_mm512_add_epi32(x,y);u[j*65]=_mm512_ternarylogic_epi64(x,y,s,0xd4);x=s;}
   HALF(WADD) DIAG(h) u+=6*65;}
  w[94*65]=A^C;w[95*65]=B^D;w[91*65]=C^w[88*65];w[96*65]=D^w[89*65];if(flip>=0&&flip>>16==bl>>2)((u64*)(w+SLT[flip>>7&127]*65))[(flip>>14&3)*2+(flip>>6&1)]^=1ULL<<(flip&63); // test hook: block<<14|word<<6|bit
  if((p&63)==63)for(int s=0;s<NSLOT;s++)for(int i=0;i<64;i++)_mm512_stream_si512(b+s*512+p-63+i,W[s*65+i]);}_mm_sfence();}
// ---- level 0: row r = 2*cap words (half, block); top layers per row, low layers and leaves per stratum
// Words are moved to the basis g^i b8^j0 b16^j1 b32^j2 (g generates the AES field), where a twiddle of GF(2^8,16,32) costs 1, 2, 4 byte products.
#define B1 _mm512_set1_epi64
#define GM _mm512_gf2p8mul_epi8
#define SB _mm512_shuffle_epi8
typedef struct{u64 m[4];}Tw; static Tw WT[4096],WH[4096],WB[32]; static V CI[8],CO[8],PX[8],SW1,SW2,SW3_,PH;
static Tw tw_(u64 x){Tw o={0};for(int i=0;x;i++,x>>=1)if(x&1)for(int r=0;r<4;r++)o.m[r]^=WB[i].m[r];return o;}
static void ntt_init(void){u64 g=0,P[64],Q[64],I[64];for(int x=2;x<256&&!g;x++){u64 a=wpt(x);if(!(kpow(a,8)^kpow(a,4)^kpow(a,3)^a^1))g=a;}
 for(int i=0;i<64;i++){Q[i]=P[i]=kmul(kmul(kpow(g,i&7),i&8?cb[8]:1),kmul(i&16?cb[16]:1,i&32?cb[32]:1));I[i]=1ULL<<i;}
 for(int b=0;b<64;b++){int p=b;while(!(Q[p]>>b&1))p++;u64 t=Q[p];Q[p]=Q[b];Q[b]=t;t=I[p];I[p]=I[b];I[b]=t;for(int i=0;i<64;i++)if(i!=b&&Q[i]>>b&1)Q[i]^=Q[b],I[i]^=I[b];}
 for(int r=0;r<8;r++)for(int j=0;j<8;j++)for(int i=0;i<8;i++){u8 a=0,b=0;for(int k=0;k<8;k++)a|=(I[8*(j^r)+k]>>(8*j+i)&1)<<k,b|=(P[8*(j^r)+k]>>(8*j+i)&1)<<k;((u8*)(CI+r))[8*j+7-i]=a;((u8*)(CO+r))[8*j+7-i]=b;((u8*)(PX+r))[8*j+i]=8*i+(j^r);}
 for(int i=0;i<32;i++)for(int r=0;r<4;r++)for(int j=0;j<8;j++){u64 x=kmul(cb[i],P[8*(j^r)]),y=0;for(int k=0;k<64;k++)if(x>>k&1)y^=I[k];WB[i].m[r]|=y&255ULL<<8*j;}
 static const u8 q[8]={0,1,4,5,2,3,6,7};for(int i=0;i<64;i++)((u8*)&SW1)[i]=(i^1)&15,((u8*)&SW2)[i]=(i^2)&15,((u8*)&SW3_)[i]=(i^3)&15,((u8*)&PH)[i]=(i>>2&1)*32+(i&3)*8+q[i>>3];for(int i=0;i<4096;i++)WT[i]=tw_(i),WH[i]=tw_(i<<12);skip_init(g);}
#define CVA(x,M,r) _mm512_gf2p8affine_epi64_epi8(_mm512_permutexvar_epi8(PX[r],x),M[r],0)
#define CV(x,M) X3(X3(CVA(x,M,0),CVA(x,M,1),CVA(x,M,2)),X3(CVA(x,M,3),CVA(x,M,4),CVA(x,M,5)),CVA(x,M,6)^CVA(x,M,7))
#define F1_(l,h,t) {l^=GM(h,t[0]);h^=l;}
#define F2_(l,h,t) {l=X3(l,GM(h,t[0]),GM(SB(h,s1),t[1]));h^=l;}
#define F4_(l,h,t) {l=X3(X3(l,GM(h,t[0]),GM(SB(h,s1),t[1])),GM(SB(h,s2),t[2]),GM(SB(h,s3),t[3]));h^=l;}
#define R8(FF) FF(a[0],a[4],t[0])FF(a[1],a[5],t[0])FF(a[2],a[6],t[0])FF(a[3],a[7],t[0])FF(a[0],a[2],t[1])FF(a[1],a[3],t[1])FF(a[4],a[6],t[2])FF(a[5],a[7],t[2])FF(a[0],a[1],t[3])FF(a[2],a[3],t[4])FF(a[4],a[5],t[5])FF(a[6],a[7],t[6])
#define T8(W) V t[7][2];for(int r=0;r<2;r++){t[0][r]=B1(W(0,0));for(int i=0;i<2;i++)t[1+i][r]=B1(W(1,i));for(int i=0;i<4;i++)t[3+i][r]=B1(W(2,i));}
#ifndef CW_
#define CW_ 2
#endif
#define WW(l,i) WT[(x0>>(m-1-l))+2*i].m[r]
// a: 2^m entries (stride as) of CW_ registers, the first nz nonzero; b: the same compactly, may equal a
static void top(const V*a_,int as,V*b,int m,int x0,int nz,int lim,V*out,long os,const V**pf){
 if(!m){V*o=out+x0*os;for(int i=0;i<CW_;i++)_mm512_stream_si512(o+i,a_[i]);return;}int h=1<<(m-1),q=h/4;const V s1=SW1,z=_mm512_setzero_si512();
 if(m%3==0&&nz==2*h&&x0+7*q<lim){T8(WW)int big=x0>>(m-3)>255;
  if(m==3){if(*pf){for(int i=0;i<8;i++)_mm_prefetch((char*)(pf[x0&255]+i),_MM_HINT_T1),_mm_prefetch((char*)(pf[(x0&255)+1]+i),_MM_HINT_T1);}
   UN for(int i=0;i<CW_;i++){V a[8];for(int k=0;k<8;k++)a[k]=a_[i+k*as];if(big){R8(F2_)}else{R8(F1_)}for(int k=0;k<8;k++)_mm512_stream_si512(out+(x0+k)*os+i,a[k]);}return;}
  for(int j=0;j<q;j++)UN for(int i=0;i<CW_;i++){V a[8];for(int k=0;k<8;k++)a[k]=a_[i+(j+k*q)*as];if(big){R8(F2_)}else{R8(F1_)}for(int k=0;k<8;k++)b[i+(j+k*q)*CW_]=a[k];}
  for(int k=0;k<8;k++)top(b+CW_*k*q,CW_,b+CW_*k*q,m-3,x0+k*q,q,lim,out,os,pf);return;}
 if(m%3==2&&nz>=h&&x0+3*h/2<lim){q=h/2;V t[3][2];for(int r=0;r<2;r++)t[0][r]=B1(WW(0,0)),t[1][r]=B1(WW(1,0)),t[2][r]=B1(WW(1,1));
  for(int j=0;j<q;j++)UN for(int i=0;i<CW_;i++){V a=a_[i+j*as],c=a_[i+(j+q)*as],d=j+h<nz?a_[i+(j+h)*as]:z,e=j+h+q<nz?a_[i+(j+h+q)*as]:z,*o=b+i+j*CW_;if(x0){F2_(a,d,t[0])F2_(c,e,t[0])F2_(a,c,t[1])F2_(d,e,t[2])}else{d^=a;e^=c;c^=a;F1_(d,e,t[2])}o[0]=a;o[q*CW_]=c;o[h*CW_]=d;o[(h+q)*CW_]=e;}
  for(int k=0;k<4;k++)top(b+CW_*k*q,CW_,b+CW_*k*q,m-2,x0+k*q,q,lim,out,os,pf);return;}
 int n1=nz>h?h:nz;V t[2]={B1(WT[x0>>(m-1)].m[0]),B1(WT[x0>>(m-1)].m[1])};
 if(m>2&&x0+q>=lim&&nz>=q&&x0>>(m-3)<256){V u=B1(WT[x0>>(m-2)].m[0]),v=B1(WT[x0>>(m-3)].m[0]),w[8]={z,v,u,GM(u,v)};w[4]=t[0];for(int k=5;k<8;k++)w[k]=GM(t[0],w[k-4]); // only the first eighth is wanted
  for(int j=0;j<q;j++)UN for(int i=0;i<CW_;i++){V a=a_[i+j*as];for(int k=1;j+k*q<nz;k++)a^=GM(a_[i+(j+k*q)*as],w[k]);b[i+j*CW_]=a;}top(b,CW_,b,m-3,x0,q,lim,out,os,pf);return;}
 for(int j=0;j<n1;j++)UN for(int i=0;i<CW_;i++){V a=a_[i+j*as],c=j+h<nz?a_[i+(j+h)*as]:z;F2_(a,c,t)b[i+j*CW_]=a;b[i+(j+h)*CW_]=c;}
 top(b,CW_,b,m-1,x0,n1,lim,out,os,pf);if(x0+h<lim)top(b+CW_*h,CW_,b+CW_*h,m-1,x0+h,n1,lim,out,os,pf);}
void wk_top(Job*J,int r){V*TR=J->tr,*b=scr()->nb,*b2=scr()->nc;const V*pf[1100];int d=J->d,nz=J->Tn*4096>>d,m=0,s=SLT[r];while(1<<m<nz)m++;
 for(int c=0;c<1<<(d-3);c+=8){for(int h=0;h<nz;h++){long p=((long)h<<(d-3))+c;const V*x=TRP(p>>9,s)+(p&511);pf[h]=x+8;if(nz>256)for(int i=0;i<8;i++)_mm_prefetch((char*)(x+8+i),_MM_HINT_T1);for(int i=0;i<8;i++)b[9*h+i]=_mm512_permutexvar_epi8(PX[0],CV(x[i],CI));}for(int h=nz;h<264;h++)pf[h]=pf[0];
  for(int i=0;i<8;i+=CW_)for(int x0=0;x0<J->t;x0+=1<<m)top(b+i,9,b2,m,x0,nz,J->t+7&~7,J->cw+((long)r<<(d-3))+c+i,(long)NSLOT<<(d-3),pf+i);}_mm_sfence();}
static inline __attribute__((always_inline)) void h16(V*k,const V*m,V c0,V c1,V tl,V th){static const u8 SC[7][16]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},{2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},{3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1},{10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6},{12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4},{9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7},{11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13}};
#define S1 _mm512_set1_epi32
#define A3 _mm512_add_epi32
 V v[16]={k[0],k[1],k[2],k[3],k[4],k[5],k[6],k[7],S1(IV[0]),S1(IV[1]),S1(IV[2]),S1(IV[3]),c0,c1,tl,th};
#define GG(a,b,c,d,i) v[a]=A3(A3(v[a],m[SC[r][i]]),v[b]);v[d]=ROR(v[d]^v[a],16);v[c]=A3(v[c],v[d]);v[b]=ROR(v[b]^v[c],12);v[a]=A3(A3(v[a],m[SC[r][i+1]]),v[b]);v[d]=ROR(v[d]^v[a],8);v[c]=A3(v[c],v[d]);v[b]=ROR(v[b]^v[c],7);
 _Pragma("GCC unroll 7")for(int r=0;r<7;r++){GG(0,4,8,12,0)GG(1,5,9,13,2)GG(2,6,10,14,4)GG(3,7,11,15,6)GG(0,5,10,15,8)GG(1,6,11,12,10)GG(2,7,8,13,12)GG(3,4,9,14,14)}
 for(int i=0;i<8;i++)k[i]=v[i]^v[i+8];}
static inline __attribute__((always_inline)) void last(V*x,const V*y,V*o,int os,int n,const u64(*tw)[2],const V*tv,int w){const V s1=SW1,s2=SW2,s3=SW3_;
 for(int g=0;g<n/2;g++,tv+=12){_mm_prefetch((char*)(x+2*n+2*g),_MM_HINT_T1);_mm_prefetch((char*)(x+2*n+2*g+1),_MM_HINT_T1);V a=y[2*g],e=y[2*g+1],t[2]={B1(tw[g][0]),B1(tw[g][1])};F2_(a,e,t)V l=SL(a,e),h=SH(a,e);
  if(w>2)F4_(l,h,tv)else F2_(l,h,tv)a=_mm512_shuffle_i64x2(l,h,0x88);e=_mm512_shuffle_i64x2(l,h,0xdd);if(w>1)F4_(a,e,(tv+4))else F2_(a,e,(tv+4))
  l=_mm512_unpacklo_epi64(a,e);h=_mm512_unpackhi_epi64(a,e);if(w>0)F4_(l,h,(tv+8))else F2_(l,h,(tv+8))a=CV(l,CO);e=CV(h,CO);o[g*os]=x[2*g]=_mm512_permutexvar_epi8(PH,SL(a,e));o[g*os+1]=x[2*g+1]=_mm512_permutexvar_epi8(PH,SH(a,e));}}
void wk_low(Job*J,int s,const u32*key,u64 kt,u32*dg){Scr*Z=scr();int d=J->d,n=1<<(d-3),ng=n/2;u64(*tw)[2]=(void*)Z->tw;V*tv=Z->tv,*b=Z->nb,*hm=Z->hm,*hs=Z->hs;long x0=(long)s<<d;const V s1=SW1; // needs t 2^d <= 2^19
 for(int j=3;j<d;j++){Tw w=tw_(x0>>j);for(int i=0;i<1<<(d-1-j);i++)for(int r=0;r<2;r++)tw[(1<<(d-1-j))+i][r]=w.m[r]^WT[2*i].m[r];}
 static const u8 P2[8]={0,0,0,0,2,2,2,2},P1[8]={0,0,4,4,2,2,6,6},P0[8]={0,2,8,10,4,6,12,14};Tw w2=tw_(x0>>2),w1=tw_(x0>>1),w0=tw_(x0);
 for(int g=0;g<ng;g++)for(int r=0;r<4;r++)for(int l=0;l<8;l++){u64*o=(u64*)(tv+12*g+r)+l;o[0]=w2.m[r]^WT[4*g+P2[l]].m[r];o[32]=w1.m[r]^WT[8*g+P1[l]].m[r];o[64]=w0.m[r]^WT[16*g+P0[l]].m[r];}
 const V ln=_mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15);
 for(int r_=0,c=0;r_<NSLOT;r_++){V*x=J->cw+((long)s*NSLOT+r_)*n,*y=x;int j=d-1;
  for(;j%3;j--,y=b){int q=1<<(j-3),k=1<<(d-1-j);for(int u=0;u<k;u++){V t[2]={B1(tw[k+u][0]),B1(tw[k+u][1])};for(int i=2*q*u;i<2*q*u+q;i++){V a=y[i],e=y[i+q];F2_(a,e,t)b[i]=a;b[i+q]=e;}}}
  for(;j>3;j-=3,y=b){int q=1<<(j-5),k=1<<(d-1-j);for(int o=0,u=0;o<n;o+=8*q,u++){
#define WL(l,i) tw[((k+u)<<l)+i][r]
    T8(WL)for(int i=o;i<o+q;i++){V a[8];for(int k=0;k<8;k++)a[k]=y[i+k*q];R8(F2_)for(int k=0;k<8;k++)b[i+k*q]=a[k];}}}
  int sl=kt&&r_>3?(r_-4)&7:r_&7;V*o=hm+2*sl;int os=17;if(x0>>18)last(x,y,o,os,n,tw+ng,tv,3);else if(x0>>17)last(x,y,o,os,n,tw+ng,tv,2);else if(x0>>16)last(x,y,o,os,n,tw+ng,tv,1);else last(x,y,o,os,n,tw+ng,tv,0);
  // keyed-data mode (kt: the leaves' tweak): the first four words are the key, and each call has the tweak of its leaf and step
  if(kt){if(r_==3)for(int g=0;g<ng;g++)for(int i=0;i<8;i++)hs[8*g+i]=hm[17*g+i];else if(r_>3&&(sl==7||r_==NSLOT-1)){u64 t=kt|(u64)c++<<30|x0;for(int g=0;g<ng;g++){for(int i=2*sl+2;i<16;i++)hm[17*g+i]=_mm512_setzero_si512();h16(hs+8*g,hm+17*g,A3(S1((u32)t+16*g),ln),S1(t>>32),S1(64),S1(27));}}}
  else if((r_&7)==7||r_==NSLOT-1){int fl=16|(c==0)|(r_==NSLOT-1?10:0);for(int g=0;g<ng;g++){if(!c)for(int i=0;i<8;i++)hs[8*g+i]=S1(key[i]);for(int i=2*(r_&7)+2;i<16;i++)hm[17*g+i]=_mm512_setzero_si512();if(r_==NSLOT-1)hm[17*g+2*(NSLOT&7)]=A3(S1(x0+16*g),ln);h16(hs+8*g,hm+17*g,S1(0),S1(0),S1(r_==NSLOT-1?8*(NSLOT&7)+8:64),S1(fl));}c++;}}
 for(int g=0;g<ng;g++)for(int i=0;i<8;i++)_mm512_i32scatter_epi32(dg+128*g+i,_mm512_slli_epi32(ln,3),hs[8*g+i],4);}
// The same transform for position-major messages of w words (pcs.rs): wk_tower converts a message, wk_ntt evaluates it on [x0, x0+2^m) below lim; m >= 3
#define LU _mm512_loadu_si512
#define SU _mm512_storeu_si512
void wk_tower(u64*o,const u64*s,long n){for(long i=0;i<n;i+=8)SU(o+i,_mm512_permutexvar_epi8(PX[0],CV(LU(s+i),CI)));}
static inline Tw twx(u64 x){Tw o;*(__m256i_u*)&o=*(__m256i_u*)(WT+(x&4095))^*(__m256i_u*)(WH+(x>>12));return o;}
int wk_ntt(u64*d,const u64*s,long w,int m,long x0,long lim,long nz,int rec){long q=w<<(m-3);const V s1=SW1,s2=SW2,s3=SW3_;V t[7][4];
 if(m%3||nz<8*q&&m>3){long h=4*q,n2=nz>h?nz-h:0,n1=nz>h?h:nz;Tw a=twx(x0>>(m-1));for(int r=0;r<4;r++)t[0][r]=B1(a.m[r]);
  for(long i=0;i<n1;i+=8){V l=LU(s+i),e=_mm512_maskz_loadu_epi64(i<n2?n2-i<8?(1<<(n2-i))-1:255:0,s+i+h);if(a.m[2]|a.m[3])F4_(l,e,t[0])else F2_(l,e,t[0])SU(d+i,l);SU(d+i+h,e);}
  if(rec){wk_ntt(d,d,w,m-1,x0,lim,n1,1);if(x0+(1L<<(m-1))<lim)wk_ntt(d+h,d+h,w,m-1,x0+(1L<<(m-1)),lim,n1,1);}return 1;}
 for(int l=0;l<3;l++){Tw a=twx(x0>>(m-1-l));for(int i=0;i<1<<l;i++)for(int r=0;r<4;r++)t[(1<<l)-1+i][r]=B1(a.m[r]^WT[2*i].m[r]);}
#define N8(FF) if(m>3)for(long i=0;i<q;i+=8){V a[8];UN for(int k=0;k<8;k++)a[k]=LU(s+i+k*q);R8(FF)UN for(int k=0;k<8;k++)SU(d+i+k*q,a[k]);}\
  else for(long i=0;i<q;i+=8){V a[8];__mmask8 z=q-i<8?(1<<(q-i))-1:255;UN for(int k=0;k<8;k++)a[k]=_mm512_maskz_loadu_epi64(k*q<nz?z:0,s+i+k*q);R8(FF)UN for(int k=0;k<8;k++)_mm512_mask_storeu_epi64(d+i+k*q,z,_mm512_permutexvar_epi8(PX[0],CV(a[k],CO)));}
 if(x0>>(m+13)){N8(F4_)}else if(x0>>(m+5)){N8(F2_)}else{N8(F1_)}
 if(rec&&m>3)for(long k=0;k<8&&x0+(k<<(m-3))<lim;k++)wk_ntt(d+k*q,d+k*q,w,m-3,x0+(k<<(m-3)),lim,q,1);return 3;}
void wk_col(Job*J,long x,u64*o){int d=J->d;for(int r=0;r<NSLOT;r++){u32*p=(u32*)J->cw+((((x>>d)*NSLOT+r)<<d)+(x&((1<<d)-16)))*2+(x&15);o[r]=p[0]|(u64)p[16]<<32;}}
void wk_get(Job*J,long p,u64*o){V*TR=J->tr;for(int r=64;r<NSLOT;r++)o[r-64]=((u64*)TRP(p>>12,SLT[r]))[p&4095];}
// o[(2*slot+half)*(NSLOT-64)+row-64] = sum_copy rl[copy] W[row,(copy,slot),half] for the slots of half-tile t
void wk_copies(Job*J,int t,int kb,const F*rl,F*o){V*TR=J->tr,k[3][64];int n=1<<(kb-2);for(int i=0;i<4*n;i++)for(int l=0;l<3;l++)((u64*)k[l])[2*i]=rl[i].w[l];
 for(int s=64;s<NSLOT;s++){const V*x=TRP(t,s);for(int g=0;g<512;g+=n){V a[6]={0};for(int i=0;i<n;i++){V w=x[g+i];_mm_prefetch((char*)(x+g+i+64),_MM_HINT_T0);for(int l=0;l<3;l++)a[l]^=CZ(w,k[l][i],0),a[3+l]^=CZ(w,k[l][i],1);}
   V u=_mm512_shuffle_i64x2(a[0],a[1],0x44)^_mm512_shuffle_i64x2(a[0],a[1],0xee),v=_mm512_shuffle_i64x2(a[2],a[2],0x4e)^a[2];V e=_mm512_shuffle_i64x2(u,v,0x88)^_mm512_shuffle_i64x2(u,v,0xdd);
   u=_mm512_shuffle_i64x2(a[3],a[4],0x44)^_mm512_shuffle_i64x2(a[3],a[4],0xee),v=_mm512_shuffle_i64x2(a[5],a[5],0x4e)^a[5];u64 r[8];_mm512_storeu_si512(r,zred(e,_mm512_shuffle_i64x2(u,v,0x88)^_mm512_shuffle_i64x2(u,v,0xdd)));
   F*q=o+(long)2*(g/n)*(NSLOT-64)+ROW[s]-64;q[0]=(F){{r[0],r[2],r[4]}};q[NSLOT-64]=(F){{r[1],r[3],r[5]}};}}}
// P[tile][register][half h][limb] = sum over the rows 64h.. of co[row mod 64] W[row,.]; o[2*slot+half] = sum_copy rl[copy] P_0
void wk_rows(Job*J,int t,const F*co,int kb,const F*rl,F*o){V*TR=J->tr,a[32][6],*P=J->tf+3072L*t,k[3][64];int n=1<<(kb-2);for(int i=0;i<8*n;i++)for(int l=0;l<3;l++)((u64*)k[l])[i]=rl[i/2].w[l];
 for(int g=0;g<512;g+=32)for(int h=0;h<2;h++){memset(a,0,sizeof a);
  for(int s=64*h;s<(h?NSLOT:64);s+=2){const V*x=TRP(t,s)+g;const u64*c=co[ROW[s]&63].w,*e=co[ROW[s+1]&63].w;V k[3];for(int l=0;l<3;l++)k[l]=_mm512_set4_epi64(e[l],c[l],e[l],c[l]);long pf=s<NSLOT-4?2048:2080-512*NSLOT;
   for(int i=0;i<32;i++){_mm_prefetch((char*)(x+pf+i),_MM_HINT_T1);_mm_prefetch((char*)(x+pf+512+i),_MM_HINT_T1);V u=x[i],v=x[i+512];for(int l=0;l<3;l++)a[i][l]=X3(a[i][l],CZ(u,k[l],0),CZ(v,k[l],16)),a[i][3+l]=X3(a[i][3+l],CZ(u,k[l],1),CZ(v,k[l],17));}}
  for(int i=0;i<32;i++)for(int l=0;l<3;l++)P[6*(g+i)+3*h+l]=zred(a[i][l],a[i][3+l]);}
 for(int g=0;g<512;g+=n,o+=2){V s[3]={0};for(int i=0;i<n;i++){V*p=P+6*(g+i),x=p[0],y=p[1],z=p[2];zmul(&x,&y,&z,k[0][i],k[1][i],k[2][i],k[0][i]^k[1][i],k[0][i]^k[2][i],k[1][i]^k[2][i]);s[0]^=x;s[1]^=y;s[2]^=z;}
  for(int l=0;l<3;l++){u64*q=(u64*)(s+l);o[0].w[l]=q[0]^q[2]^q[4]^q[6];o[1].w[l]=q[1]^q[3]^q[5]^q[7];}}}
void*wk_p(Job*J){return J->tf;}
// ---- skip round on bytes: a register is one 32-bit word of two instances at one point, bit b of instance n in byte 32n+(b^7)
#define AF(x,m) _mm512_gf2p8affine_epi64_epi8(x,m,0)
#define PB _mm512_permutexvar_epi8
#define WS 273
static u64 EM[129],GB[8],PM[4];static V RX[5],BX[7];
static u64 mat(const u8*im){u64 m=0;for(int i=0;i<8;i++)for(int k=0;k<8;k++)m|=(u64)(im[k]>>i&1)<<(8*(7-i)+k);return m;} // input bit k -> im[k]
static u8 aes(u64 x){for(int v=0;;v++){u64 s=0;for(int i=0;i<8;i++)if(v>>i&1)s^=GB[i];if(s==x)return v;}}
static void skip_init(u64 g){u8 im[8];for(int i=0;i<8;i++)GB[i]=kpow(g,i); // plane (u,i) sits in bit 7-4u-i
 for(int e=0;e<129;e++){for(int k=0;k<8;k++)im[7-k]=aes(e<128?kmul(RV[k&3],wpt(2*e)^(k<4)):RV[k&3]);EM[e]=mat(im);}
 for(int u=0;u<2;u++){u8 c[8]={0};memset(im,0,8);for(int i=0,m=0;i<4;i++)for(int j=i+1;j<4;j++,m++){im[7-4*u-i]|=1<<m;im[7-4*u-j]|=1<<m;for(int v=0;v<16;v++){u64 s=0;for(int k=0;k<4;k++)if(v>>k&1)s^=KB[k];if(s==kmul(RV[i],RV[j]))c[m]=v<<4*u;}}PM[u]=mat(im);PM[2+u]=mat(c);}
 static const u8 n[5]={16,12,8,7,31};for(int i=0;i<64;i++){for(int r=0;r<5;r++)((u8*)(RX+r))[i]=(i&32)|(((i^7)+n[r])&31)^7;for(int r=0;r<7;r++)((u8*)(BX+r))[i]=(i&32)|(24+r)^7;}}
static u64 bm(u32 x){u64 m=0;for(int i=0;i<64;i++)m|=(u64)(x>>((i^7)&31)&1)<<i;return m;}
#define IL(j,x) UN for(int p=0;p<16;p+=2<<j){V t=B1(WT[((x)+p)>>j].m[0]);UN for(int i=p;i<p+(1<<j);i++){a[i+(1<<j)]^=a[i];if(!__builtin_constant_p((x)+p)||(x)+p)a[i]^=GM(a[i+(1<<j)],t);}}
#define FL(j,x) UN for(int p=0;p<16;p+=2<<j){V t=B1(WT[((x)+p)>>j].m[0]);UN for(int i=p;i<p+(1<<j);i++){a[i]^=GM(a[i+(1<<j)],t);a[i+(1<<j)]^=a[i];}}
#define TQ(c,x) T[c*ts+e]=AF(id,_mm512_permutexvar_epi32(jd,x));
#define TP(n,i_,pf) const V jd=_mm512_setr_epi32(0,8,1,9,2,10,3,11,4,12,5,13,6,14,7,15),id=B1(i_);for(int e=0;e<n;e++,s+=4){V l=_mm512_unpacklo_epi8(s[0],s[1]),h=_mm512_unpackhi_epi8(s[0],s[1]),a=_mm512_unpacklo_epi8(s[2],s[3]),b=_mm512_unpackhi_epi8(s[2],s[3]);\
  TQ(0,_mm512_unpacklo_epi16(l,a))TQ(1,_mm512_unpackhi_epi16(l,a))TQ(2,_mm512_unpacklo_epi16(h,b))TQ(3,_mm512_unpackhi_epi16(h,b))}
static __attribute__((noinline)) void ps1(const V*s,int k,V*E,V*T,int ts){s+=32*k;TP(8,0x0102040810204080ULL,(k<14?64:2624))
 for(int c=0;c<4;c++){V a[16];UN for(int e=0;e<8;e++)a[2*e]=AF(T[c*ts+e],B1(EM[8*k+e])),a[2*e+1]=AF(T[c*ts+e],B1(EM[128]));IL(1,16*k)IL(2,16*k)IL(3,16*k)UN for(int i=0;i<16;i++)E[c*WS+17*k+i]=a[i];}}
static __attribute__((noinline)) void ps2(V*E,int n){for(int w=0;w<n;w++)for(int o=0;o<16;o++){V a[16],*e=E+w*WS+o;UN for(int i=0;i<16;i++)a[i]=e[17*i];IL(0,0)IL(1,0)IL(2,0)IL(3,0)FL(3,16)FL(2,16)FL(1,16)FL(0,16)UN for(int i=0;i<16;i++)e[17*i]=a[i];}}
static __attribute__((noinline)) void ps3(const V*E,int n,int k,V*o,int os){for(int w=0;w<n;w++){V a[16];UN for(int i=0;i<16;i++)a[i]=E[w*WS+17*k+i];FL(3,256+16*k)FL(2,256+16*k)FL(1,256+16*k)UN for(int i=0;i<16;i++)o[w*os+i]=a[i];}}
static __attribute__((noinline)) void inn(const V*P,V*ac,const V*K){V R[8][4];const V id=B1(0x8040201008040201ULL),poly=B1(0x1b),tr=PX[0];
 for(int q=0;q<4;q++){V w[6];UN for(int j=0;j<6;j++){const char*p=(char*)(P+4*j+2*(q&1))+32*(q>>1);R[j][q]=w[j]=PB(tr,AF(id,H2(p,p+64)));}R[6][q]=X3(X3(w[0],w[1],w[2]),w[3],w[4])^w[5];
  V x=w[0];UN for(int j=1;j<6;j++)x=_mm512_ternarylogic_epi64(_mm512_add_epi64(x,x)^w[j],_mm512_srai_epi64(x,63),poly,0x78);R[7][q]=x;}
 for(int B=0;B<8;B++){V k=K[2*B],l=K[2*B+1],*r=R[B];ac[2*B]=X3(X3(ac[2*B],CZ(r[0],k,0),CZ(r[1],k,16)),CZ(r[2],l,0),CZ(r[3],l,16));ac[2*B+1]=X3(X3(ac[2*B+1],CZ(r[0],k,1),CZ(r[1],k,17)),CZ(r[2],l,1),CZ(r[3],l,17));}}
#define PD(a,b) (AF(AF(a,p0)&AF(b,p0),p2)^AF(AF(a,p1)&AF(b,p1),p3))
#define PE(j,a0,a1,b0,b1,c0,c1) {V z=GM(a0,b0);P[4*j+c]=X3(z,GM(GM(a1,b1),cc),c0);P[24+4*j+c]=X3(z,GM(a0^a1,b0^b1),c1);}
#define GH(AD_,RT) AD_(0,A,B)AD_(1,A,x)RT(D,A,0)AD_(2,C,D)RT(B,C,1)AD_(3,A,B)AD_(4,A,y)RT(D,A,2)AD_(5,C,D)RT(B,C,3)
#define SHL(o) _mm512_maskz_permutexvar_epi8(~0x8000000080ULL,r4,o)
void wk_skip(Job*J,int t0,int t1,void*out){Scr*Z=scr();const V*TR=J->tr;const Wt*w=&J->w;V*ac=(V*)Z->acc,*E=Z->e,*S_=Z->s,*SD=Z->sd,T[24*17],P[48],K[16];memset(ac,0,sizeof Z->acc);u64 kt[8][256],ki[8][2],iv[4],lf=bm(255);for(int i=0;i<4;i++)iv[i]=bm(IV[i]);
 for(int B=0;B<8;B++){eqk(kt[B],w->r[B]+6,w->lt);eqk(ki[B],w->r[B]+1,1);}const V p0=B1(PM[0]),p1=B1(PM[1]),p2=B1(PM[2]),p3=B1(PM[3]),r4=RX[4];
 for(int t=t0;t<t1;t++)for(int h=-1;h<14;h++){int g=h<0?14:h,dg=h&1;for(int B=0;B<16;B++){u64 k=kmul(kt[B/2][t],ki[B/2][B&1]),a=kmul(k,w->kg[B/2][g][0]),b=kmul(k,w->kg[B/2][g][1]);K[B]=_mm512_set4_epi64(b,a,b,a);}
  const V*s=TRP(t,h<0?84:6*h);
  if(h<0){
#define IN(S,s) V q=S[15*s];for(int c=0;c<4;c++)S[(8+c)*s]=_mm512_maskz_permutexvar_epi8(iv[c],BX[0],q);S[14*s]=_mm512_maskz_mov_epi8(lf,S[14*s]);S[15*s]=_mm512_maskz_mov_epi8(lf,q);
#define XW(S,s) S[(j<2?4*j+c:4*j+8+c)*s]
   for(int k=0;k<16;k++){static const u8 d[7]={16,20,24,28,0,4,12};for(int j=0;j<7;j++)ps1(s+j*512,k,S_+d[j]*WS,SD+d[j]*129+8*k,129);for(int j=0;j<2;j++)ps1(s+(8+j)*512,k,E+4*j*WS,T+32*j,8);
    for(int e=0;e<8;e++){V*u=SD+8*k+e;IN(u,129)for(int j=0;j<6;j++)for(int c=0;c<4;c++){V a=PB(BX[1+j],q),b=T[32*(j&1)+8*c+e]^XW(u,129);P[4*j+c]=PD(a,b);}inn(P,ac+16*(8*k+e),K);}}
   ps2(S_,8);ps2(S_+12*WS,20);ps2(E,8);
   for(int k=0;k<16;k++){ps3(S_,8,k,S_+17*k,WS);ps3(S_+12*WS,20,k,S_+12*WS+17*k,WS);ps3(E,8,k,T,17);
    for(int e=0;e<16;e+=2){V*u=S_+17*k+e,*v=u+1,q1=v[15*WS],cc=B1(WT[128+8*k+e/2].m[0]),z0=_mm512_setzero_si512();{IN(v,WS)}IN(u,WS)for(int i=0;i<24;i++)_mm_prefetch((char*)(TRP(t,0)+192*k+12*e+i),_MM_HINT_T1);
     for(int j=0;j<6;j++)for(int c=0;c<4;c++){V a0=PB(BX[1+j],q),a1=PB(BX[1+j],q1),b0=T[(4*(j&1)+c)*17+e]^XW(u,WS),b1=T[(4*(j&1)+c)*17+e+1]^XW(v,WS);PE(j,a0,a1,b0,b1,z0,z0)}inn(P,ac+16*(128+16*k+e),K);inn(P+24,ac+16*(129+16*k+e),K);}}
   continue;}
  for(int k=0;k<16;k++){for(int j=0;j<6;j++)ps1(s+j*512,k,E+4*j*WS,T+32*j,8);
   for(int e=0;e<8;e++){for(int c=0;c<4;c++){V*u=SD+8*k+e,*pb=u+(4+((c+dg)&3))*129,*pc=u+(8+((c+2*dg)&3))*129,*pd=u+(12+((c+3*dg)&3))*129,A=u[c*129],B=*pb,C=*pc,D=*pd,x=u[(16+SCH[h/2][dg*8+2*c])*129],y=u[(16+SCH[h/2][dg*8+2*c+1])*129];
#define A1(j,x,y) {V ci=SHL(T[32*j+8*c+e]),a=x^ci,b=y^ci;P[4*j+c]=PD(a,b);x=a^y;}
#define R1(x,y,r) x=PB(RX[r],x^y);
     GH(A1,R1)u[c*129]=A;*pb=B;*pc=C;*pd=D;}inn(P,ac+16*(8*k+e),K);}}
  ps2(E,24);const V*nx=h<13?s+3072:TRP(t+1,84);
  for(int k=0;k<16;k++){ps3(E,24,k,T,17);
   for(int e=0;e<16;e+=2){V cc=B1(WT[128+8*k+e/2].m[0]);for(int c=0;c<4;c++){V*u=S_+17*k+e,*pa=u+c*WS,*pb=u+(4+((c+dg)&3))*WS,*pc=u+(8+((c+2*dg)&3))*WS,*pd=u+(12+((c+3*dg)&3))*WS,*x=u+(16+SCH[h/2][dg*8+2*c])*WS,*y=u+(16+SCH[h/2][dg*8+2*c+1])*WS,A[2]={pa[0],pa[1]},B[2]={pb[0],pb[1]},C[2]={pc[0],pc[1]},D[2]={pd[0],pd[1]};
#define A2(j,x,y) {V o0=T[(4*j+c)*17+e],o1=T[(4*j+c)*17+e+1],c0=SHL(o0),c1=SHL(o1),a0=x[0]^c0,a1=x[1]^c1,b0=y[0]^c0,b1=y[1]^c1;x[0]=a0^y[0];x[1]=a1^y[1];PE(j,a0,a1,b0,b1,o0^c0,o1^c1)}
#define R2(x,y,r) x[0]=PB(RX[r],x[0]^y[0]);x[1]=PB(RX[r],x[1]^y[1]);
     UN for(int i=0;i<6;i++)_mm_prefetch((char*)nx++,_MM_HINT_T1);GH(A2,R2)pa[0]=A[0];pa[1]=A[1];pb[0]=B[0];pb[1]=B[1];pc[0]=C[0];pc[1]=C[1];pd[0]=D[0];pd[1]=D[1];}inn(P,ac+16*(128+16*k+e),K);inn(P+24,ac+16*(129+16*k+e),K);}}}
 memcpy(out,ac,sizeof Z->acc);} // group 15 (linear rows) contributes zero for a valid trace
// ---- conjugate round
void wk_y(Job*J,const X(*acc)[8][8],int j,F*y){Wt*w=&J->w;F M[3072],o[1024],om[256],tau[4],*m=J->mj[j<0?0:j],s=F0;if(j<0){for(int p=0;p<3072;p++){F s=F0;for(int B=0;B<8;B++)s=fadd(s,fmulk(w->u[B],kred(_mm_loadu_si128(&acc[p>>3][B][(p&1)*4+(p>>1&3)]))));J->m[p]=s;}return;}
 F rh[8];for(int i=0;i<8;i++)rh[i]=ffrob(w->rho[i],j);for(int i=0;i<4;i++)tau[i]=ffrob(w->tau[i],j);for(int p=0;p<3072;p++)M[p]=J->m[p],J->m[p]=fsq(M[p]);eqf(om,rh,8);F c=cj(tau);memset(m,0,24576);
 for(int d=0;d<256;d++){int u=d&1,e=d>>1;for(int i=0;i<4;i++)AD(m[d],fmulk(M[8*e+4*u+i],KB[i]));for(int i=0;i<8;i++)AD(m[256+d],fmulk(M[1024+8*d+i],GB[i]));
  if(u){AD(m[255+d],fmulk(m[256+d],wpt(255+d)));AD(m[256+d],m[255+d]);}o[d]=fmul(om[d],c);AD(s,fmul(o[d],m[d]));}
 y[j]=s;memcpy(m+512,m,512*24);fft(m+512,9,0,1);for(int i=512;i<768;i++)AD(m[i],fmulk(m[i+256],cb[1]));fft(m+512,8,512,0);ext3(o);for(int i=0;i<768;i++)m[i]=fmul(m[i],o[i]);}
void wk_h(Job*J,const F*g,F*H){for(int i=0;i<768;i++){F s=F0;for(int j=7;j>=0;j--)s=fadd(fmul(s,*g),J->mj[j][i]);H[i]=s;}
 for(int i=0;i<3;i++)fft(H+256*i,8,256*i,1);for(int i=0;i<256;i++){AD(H[256+i],H[i]);AD(H[512+i],fadd(H[i],fmulk(H[256+i],cb[1])));}}
void wk_z(Job*J,const F*g,const F*z,F*co){F L[256],G[8];lag(*z,L);for(int p=0;p<1024;p++)co[p]=fmulk(L[(p>>2&254)|(p&1)],RV[p>>1&3]);conjw(J->w.tau,J->w.rho,*g,L,G);lcinit(J,&J->w,G);
 for(int e=0;e<128;e++)for(int j=0;j<24;j++){u64 x=0;for(int k=0;k<8;k++)x|=(u64)((u8*)(co+8*e+(k&3)*2+k/4))[j]<<8*k;J->cm[e][j]=_mm_cvtsi128_si64(_mm_gf2p8affine_epi64_epi8(_mm_set1_epi64x(0x0102040810204080ULL),_mm_set1_epi64x(x),0));}}
// f = sum over the 1,024 planes; o[limb][instance][column][bit]
static __attribute__((noinline)) void fold(Job*J,V*T,const V*s,long pf,V*o){int ts=129;const V*nx=s+pf;{TP(128,0x8040201008040201ULL,pf)}u8 ix[64];for(int i=0;i<64;i++)ix[i]=(i>>1&7)*8+(i>>4)*2+(i&1);const V px=_mm512_loadu_si512(ix);
 for(int c=0;c<4;c++){V a[24];UN for(int j=0;j<24;j++)a[j]=_mm512_setzero_si512();for(int e=0;e<128;e+=2){V x=T[c*ts+e],y=T[c*ts+e+1];const u64*m=J->cm[e];_mm_prefetch((char*)nx,_MM_HINT_T1);_mm_prefetch((char*)(nx+1),_MM_HINT_T1);nx+=2;UN for(int j=0;j<24;j++)a[j]=X3(a[j],AF(x,B1(m[j])),AF(y,B1(m[24+j])));}
  UN for(int l=0;l<3;l++){V u[8],v[8];UN for(int j=0;j<8;j+=2){V x=PB(px,a[8*l+j]),y=PB(px,a[8*l+j+1]);u[j/2]=_mm512_unpacklo_epi8(x,y);u[4+j/2]=_mm512_unpackhi_epi8(x,y);}
   UN for(int j=0;j<4;j++)v[(j&2)*2+(j&1)]=_mm512_unpacklo_epi16(u[2*j],u[2*j+1]),v[(j&2)*2+2+(j&1)]=_mm512_unpackhi_epi16(u[2*j],u[2*j+1]);
   UN for(int j=0;j<4;j++){V*q=o+32*l+(j&2)*8+4*c+2*(j&1);q[0]=_mm512_unpacklo_epi32(v[2*j],v[2*j+1]);q[1]=_mm512_unpackhi_epi32(v[2*j],v[2*j+1]);}}}}
static __attribute__((noinline)) void vfold(V*w,const V*l,const V*h,F r,int n,int s){V x=B1(r.w[0]),y=B1(r.w[1]),z=B1(r.w[2]);for(int i=0;i<n;i++){V a=l[i]^h[i],b=l[i+s]^h[i+s],c=l[i+2*s]^h[i+2*s];zmul(&a,&b,&c,x,y,z,x^y,x^z,y^z);w[i]=l[i]^a;w[i+s]=l[i+s]^b;w[i+2*s]=l[i+2*s]^c;}}
// weights of ne keys (side or instance, column pair): OM[e/2][column][limb][4j+i]
static __attribute__((noinline)) void omega(Job*J,Scr*Z,u64 keys[8][8],int ne){for(int B=7;B>=0;B--)for(int l=0;l<3;l++)for(int e=0;e<ne;e++){u64 k=keys[B][e];V a[9];
   if(B<6)for(int i=0;i<8;i++)a[i]=((V*)PQ[0][e][l])[i]^_mm512_loadu_si512(PQ[1][e][l]+8*i+5-B);else for(int i=0;i<8;i++)a[i]=_mm512_setzero_si512();a[8]=_mm512_setzero_si512();
   for(int n=0;n<8;n++,k>>=8){const V*p=(V*)NT[B][l][k&15]+n,*q=(V*)NT[B][l][16+(k>>4&15)]+n;for(int i=0;i<8;i++)a[i]=X3(a[i],p[i],q[i]);if(B==7)a[8]=X3(a[8],p[8],q[8]);}
   if(B<6)for(int i=0;i<8;i++)OM[2*e+i/4][24*l+4*B+(i&3)]=a[i];else for(int i=0;i<9;i++)((V*)PQ[B-6][e][l])[i]=a[i];}}
// round k<lt: tile variable k; k=lt: the instance; k=lt+1: only fold and export (a,b,c,weight over the gates; zb over bit*256+word)
void wk_pre(Job*J,int k,const F*x){int lt=J->w.lt;if(k)lcbind(J,&J->w,k-1<lt?5+k:1,*x);mknt(J);for(int B=0;B<8;B++){eqk(J->kt[B],J->w.r[B]+6+k,k<lt?lt-k:0);eqk(J->ki[B],J->w.r[B]+1,k<=lt);}}
#define AL _mm512_alignr_epi64
void wk_round(Job*J,int k,int T,const F*xp,F*out){Scr*Z=scr();V*TR=J->tr,(*ab)[72]=Z->ab;u64 keys[8][8];int lt=J->w.lt,Tn=J->Tn,two=k<lt,fin=k>lt,nu=two?4:2-fin,tt[2]={two?(2*T)<<k:0,(2*T+1)<<k};F x=*xp;memset(MA,0,sizeof MA);if(tt[1]>=Tn)tt[1]=J->cap; // a zero tile
 for(int h=-1;h<14+fin;h++){int g=h<0?14:h==14?15:h,s0=h<0?84:6*h,nj=h<0?NIO:g<15?6:0,dg=h&1;
  for(int s=0;s<=two;s++){int t=tt[s];if(t<Tn)for(int j=s0;j<s0+nj;j++){V*p=CF(t,j);if(!k)fold(J,Z->e,TRP(t,j),j+1<s0+nj?512:TRP(tt[1]<Tn?tt[!s]:t,s?6*h+6:s0)-TRP(t,j),p);else if(fin)vfold(p,p,p+16,x,16,32);else vfold(p,p,CF(t+(1<<(k-1))<Tn?t+(1<<(k-1)):J->cap,j),x,32,32);}}
  for(int B=0;B<8;B++)for(int q=0;q<2*nu;q++)keys[B][q]=kmul(kmul(J->kt[B][two?2*T+q/4:0],J->ki[B][q>>1&1]),J->w.kg[B][g][q&1]);omega(J,Z,keys,2*nu);
  for(int n=0;n<=two;n++)for(int c=0;c<4;c++){for(int s=0;s<=!fin;s++)for(int l=0;l<3&&g<15;l++){int u=two?2*s+n:s;V*f=CF(tt[u/2],0)+32*l+16*(u&1),*st=Z->s+(u*3+l)*64,*o=ab[s]+24*l;
     if(h<0){const u64*q=(u64*)(f+90*96+15);for(int i=0;i<4;i++){st[4*c+i]=f[88*96+4*c+i];st[16+4*c+i]=f[89*96+4*c+i];st[32+4*c+i]=_mm512_maskz_set1_epi64(IV[c]>>8*i,q[0]);st[48+4*c+i]=c<2||!i?f[90*96+4*c+i]:_mm512_setzero_si512();
       for(int j=0;j<6;j++)o[4*j+i]=B1(q[1+j]),o[144+4*j+i]=f[(92+(j&1))*96+4*c+i]^f[(j<2?88+j:82+j)*96+4*c+i],o[288+4*j+i]=_mm512_setzero_si512();}continue;}
     int m0=SCH[h/2][dg*8+2*c],m1=SCH[h/2][dg*8+2*c+1];V*pa=st+4*c,*pb=st+16+4*((c+dg)&3),*pc=st+32+4*((c+2*dg)&3),*pd=st+48+4*((c+3*dg)&3),*x=f+(84+m0/4)*96+4*(m0&3),*y=f+(84+m1/4)*96+4*(m1&3),A[4],B[4],C[4],D[4];f+=s0*96+4*c;UN for(int i=0;i<4;i++)A[i]=pa[i],B[i]=pb[i],C[i]=pc[i],D[i]=pd[i];
#define A4(j,x,y) UN for(int i=0;i<4;i++){V w=f[96*j+i],ci=AL(w,i?f[96*j+i-1]:_mm512_setzero_si512(),7),a=x[i]^ci;o[4*j+i]=a;o[144+4*j+i]=y[i]^ci;o[288+4*j+i]=w^ci;x[i]=a^y[i];}
#define RN(r) (r==0?16:r==1?12:r==2?8:7)
#define R4(x,y,r) {V t[4];UN for(int i=0;i<4;i++)t[i]=x[i]^y[i];UN for(int i=0;i<4;i++)x[i]=AL(t[(i+RN(r)/8+1)&3],t[(i+RN(r)/8)&3],RN(r)&7);}
     GH(A4,R4)UN for(int i=0;i<4;i++)pa[i]=A[i],pb[i]=B[i],pc[i]=C[i],pd[i]=D[i];}
#define GT(p,s) (F){{((u64*)(p))[i],((u64*)(p))[i+s],((u64*)(p))[i+2*s]}}
    if(!fin)vmsg(ab[0],ab[1],ab[2],ab[3],ab[4],ab[5],OM[4*n+c],OM[4*(n+1+two)+c]);
    else for(int i=0;i<192;i++){F*o=out+(g<<10|i>>5<<7|c<<5|(i&31));if(g<15)o[0]=GT(ab[0],192),o[16384]=GT(ab[2],192),o[32768]=GT(ab[4],192);o[49152]=GT(OM[c],192);}}}
 if(fin)for(int j=0;j<NSLOT;j++)for(int i=0;i<128;i++)out[65536+(i&63)*256+2*ROW[j]+i/64]=GT(CF(0,j),256);else for(int i=0;i<3;i++)out[i]=acf(MA[i]);}
