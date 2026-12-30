#include <vector>
#include <string>
#include <unordered_map>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cmath>
#include <cstdint>
#include <span>
#include <string_view>
#include <queue>
#include <charconv>
#include <memory>
using namespace std; using i64=long long; using u64=unsigned long long;
struct Body{double x,y,z,vx,vy,vz,m;};
i64 sieve(size_t n){vector<uint8_t>a(n,1);for(size_t i=2;i*i<n;i++)if(a[i]==1)for(size_t j=i*i;j<n;j+=i)a[j]=0;i64 c=0;for(size_t k=2;k<n;k++)if(a[k]==1)c++;return c;}
void matmul(span<const double>a,span<const double>b,span<double>c,size_t n){for(size_t i=0;i<n;i++)for(size_t k=0;k<n;k++){double t=a[i*n+k];for(size_t j=0;j<n;j++)c[i*n+j]+=t*b[k*n+j];}}
i64 mat(size_t n){vector<double>a,b,c;a.reserve(n*n);b.reserve(n*n);c.reserve(n*n);for(size_t i=0;i<n*n;i++){a.push_back(i%7);b.push_back(i%5);c.push_back(0);}matmul(a,b,c,n);return (i64)c[n+1];}
static u64 nxt(u64 s){return s*6364136223846793005ull+1442695040888963407ull;}
i64 sortb(size_t n){vector<i64>v;v.reserve(n);u64 s=42;for(size_t i=0;i<n;i++){s=nxt(s);v.push_back((i64)(s>>33));}sort(v.begin(),v.end());return v[n/2];}
i64 hashb(i64 n){unordered_map<i64,i64>m;u64 s=7;for(i64 i=0;i<n;i++){s=nxt(s);m[(i64)(s>>44)]=i;}i64 t=0;for(i64 k=0;k<n;k++){auto it=m.find(k);if(it!=m.end())t+=it->second;}return t;}
i64 text(i64 n){string s;for(i64 i=0;i<n;i++){s+="hello ";s.push_back(65);}i64 t=0;for(unsigned char b:s)if(b==108)t++;return t;}
i64 nbody(i64 steps){vector<Body>b;for(int i=0;i<5;i++){double f=i;b.push_back({f*1.5,f*f,3.0-f,0.1*f,0.2,-0.1*f,1.0+f});}
 for(i64 st=0;st<steps;st++){for(size_t i=0;i<b.size();i++)for(size_t j=i+1;j<b.size();j++){double dx=b[i].x-b[j].x,dy=b[i].y-b[j].y,dz=b[i].z-b[j].z;double d2=dx*dx+dy*dy+dz*dz+0.01;double mag=0.001/(d2*sqrt(d2));double mj=b[j].m*mag,mi=b[i].m*mag;b[i].vx-=dx*mj;b[i].vy-=dy*mj;b[i].vz-=dz*mj;b[j].vx+=dx*mi;b[j].vy+=dy*mi;b[j].vz+=dz*mi;}
 for(size_t i=0;i<b.size();i++){b[i].x+=0.001*b[i].vx;b[i].y+=0.001*b[i].vy;b[i].z+=0.001*b[i].vz;}}return (i64)(b[0].x*1e9);}
i64 maxf(size_t n){vector<double>v;v.reserve(n);u64 s=5;for(size_t i=0;i<n;i++){s=nxt(s);v.push_back((double)(s>>40));}double t=0;for(int r=0;r<100;r++){double best=-1;for(double x:v)if(x>best)best=x;t+=best+r;}return (i64)t;}
i64 collatz(i64 n){i64 best=0;for(i64 i=1;i<n;i++){i64 x=i,c=0;while(x!=1){x=(x&1)==0?x>>1:3*x+1;c++;}if(c>best)best=c;}return best;}
struct H{using is_transparent=void;size_t operator()(string_view s)const{return hash<string_view>{}(s);}};
i64 words(i64 n){unordered_map<string,i64,H,equal_to<>>m;u64 s=9;for(i64 i=0;i<n;i++){s=nxt(s);string k="key";k.push_back((char)(97+(s>>40)%26));k.push_back((char)(97+(s>>45)%26));auto it=m.find(string_view(k));i64 c=it==m.end()?0:it->second;m[std::move(k)]=c+1;}auto it=m.find(string_view("keyab"));return (i64)m.size()*1000000+(it==m.end()?0:it->second);}
i64 heap(i64 n){using P=pair<i64,i64>;priority_queue<P,vector<P>,greater<>>h;u64 s=11;for(i64 i=0;i<n;i++){s=nxt(s);h.push({(i64)(s>>33),i});}i64 sum=0,ids=0;while(!h.empty()){auto [k,i]=h.top();h.pop();sum=(sum*31+k)%1000000007;ids+=i;}return sum+ids;}
i64 floats(i64 n){u64 s=13;i64 total=0;double sum=0;for(i64 i=0;i<n;i++){s=nxt(s);char b[40];auto r=to_chars(b,b+40,(double)(s>>34)/1000.0);string t(b,r.ptr);total+=t.size();double x;from_chars(t.data(),t.data()+t.size(),x);sum+=x;}return total+(i64)sum;}
struct Tree{unique_ptr<Tree>left,right;};
Tree grow(int d){if(!d)return{};return{make_unique<Tree>(grow(d-1)),make_unique<Tree>(grow(d-1))};}
i64 size(const Tree&t){return 1+(t.left?size(*t.left):0)+(t.right?size(*t.right):0);}
i64 split(i64 n){u64 s=17;string t;for(i64 i=0;i<n;i++){s=nxt(s);t+=to_string(s>>50);t+=' ';}i64 total=0;size_t at=0;for(;;){size_t e=t.find(' ',at);string_view w=string_view(t).substr(at,e==string::npos?e:e-at);total+=(i64)w.size()*(total&3)+1;if(e==string::npos)break;at=e+1;}return total;}
i64 sorttext(size_t n){vector<string>v;u64 s=19;for(size_t i=0;i<n;i++){s=nxt(s);v.push_back("user"+to_string(s>>40));}sort(v.begin(),v.end());return (i64)v[n/2].size()*1000+(i64)v[0].size();}
i64 run(i64 k){switch(k){case 0:return sieve(5000000);case 1:return mat(400);case 2:return sortb(1000000);case 3:return hashb(1000000);case 4:return text(2000000);case 5:return nbody(300000);case 6:return maxf(1000000);case 7:return collatz(300000);case 8:return words(1000000);case 9:return heap(300000);case 10:return floats(300000);case 11:return size(grow(18));case 12:return split(500000);default:return sorttext(200000);}}
int main(){for(int k=0;k<14;k++){double best=1e300;i64 sum=0;for(int r=0;r<9;r++){auto a=chrono::steady_clock::now();sum=run(k);double d=chrono::duration<double,milli>(chrono::steady_clock::now()-a).count();if(d<best)best=d;}printf("%lld\n%.17g\n",sum,best);}}
