use std::collections::HashMap; use std::time::Instant;
#[derive(Clone,Copy)] struct Body{x:f64,y:f64,z:f64,vx:f64,vy:f64,vz:f64,m:f64}
fn sieve(n:usize)->i64{let mut a=vec![1u8;n];let mut i=2;while i*i<n{if a[i]==1{let mut j=i*i;while j<n{a[j]=0;j+=i;}}i+=1;}let mut c=0;for k in 2..n{if a[k]==1{c+=1}}c}
fn matmul(a:&[f64],b:&[f64],c:&mut[f64],n:usize){for i in 0..n{for k in 0..n{let t=a[i*n+k];for j in 0..n{c[i*n+j]+=t*b[k*n+j];}}}}
fn mat(n:usize)->i64{let mut a=Vec::with_capacity(n*n);let mut b=Vec::with_capacity(n*n);let mut c=Vec::with_capacity(n*n);for i in 0..n*n{a.push((i%7)as f64);b.push((i%5)as f64);c.push(0.0);}matmul(&a,&b,&mut c,n);c[n+1] as i64}
fn nxt(s:u64)->u64{s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407)}
fn sort(n:usize)->i64{let mut v:Vec<i64>=Vec::with_capacity(n);let mut s=42u64;for _ in 0..n{s=nxt(s);v.push((s>>33)as i64);}v.sort_unstable_by(|a,b|a.cmp(b));v[n/2]}
fn hash(n:i64)->i64{let mut m:HashMap<i64,i64>=HashMap::new();let mut s=7u64;for i in 0..n{s=nxt(s);m.insert((s>>44)as i64,i);}let mut t=0;for k in 0..n{t+=m.get(&k).copied().unwrap_or(0);}t}
fn text(n:i64)->i64{let mut s=String::new();for _ in 0..n{s.push_str("hello ");s.push('A');}let mut t=0;for b in s.as_bytes(){if *b==108{t+=1}}t}
fn nbody(steps:i64)->i64{let mut b:Vec<Body>=Vec::new();for i in 0..5{let f=i as f64;b.push(Body{x:f*1.5,y:f*f,z:3.0-f,vx:0.1*f,vy:0.2,vz:-0.1*f,m:1.0+f});}
 for _ in 0..steps{for i in 0..b.len(){for j in i+1..b.len(){let dx=b[i].x-b[j].x;let dy=b[i].y-b[j].y;let dz=b[i].z-b[j].z;let d2=dx*dx+dy*dy+dz*dz+0.01;let mag=0.001/(d2*d2.sqrt());let mj=b[j].m*mag;let mi=b[i].m*mag;b[i].vx-=dx*mj;b[i].vy-=dy*mj;b[i].vz-=dz*mj;b[j].vx+=dx*mi;b[j].vy+=dy*mi;b[j].vz+=dz*mi;}}
 for i in 0..b.len(){b[i].x+=0.001*b[i].vx;b[i].y+=0.001*b[i].vy;b[i].z+=0.001*b[i].vz;}}(b[0].x*1.0e9)as i64}
fn maxf(n:usize)->i64{let mut v:Vec<f64>=Vec::with_capacity(n);let mut s=5u64;for _ in 0..n{s=nxt(s);v.push((s>>40)as f64);}let mut t=0.0;for r in 0..100{let mut best=-1.0;for &x in &v{if x>best{best=x}}t+=best+(r as f64);}t as i64}
fn collatz(n:i64)->i64{let mut best=0;for i in 1..n{let mut x=i;let mut c=0;while x!=1{x=if x&1==0{x>>1}else{3*x+1};c+=1;}if c>best{best=c}}best}
fn words(n:i64)->i64{let mut m:HashMap<String,i64>=HashMap::new();let mut s=9u64;for _ in 0..n{s=nxt(s);let mut k=String::from("key");k.push((97+(s>>40)%26)as u8 as char);k.push((97+(s>>45)%26)as u8 as char);let c=m.get(k.as_str()).copied().unwrap_or(0);m.insert(k,c+1);}m.len()as i64*1000000+m.get("keyab").copied().unwrap_or(0)}
fn heap(n:i64)->i64{use std::cmp::Reverse;let mut h=std::collections::BinaryHeap::new();let mut s=11u64;for i in 0..n{s=nxt(s);h.push(Reverse(((s>>33)as i64,i)));}let mut sum=0;let mut ids=0;while let Some(Reverse((k,i)))=h.pop(){sum=(sum*31+k)%1000000007;ids+=i;}sum+ids}
fn floats(n:i64)->i64{let mut s=13u64;let mut total=0;let mut sum=0.0;for _ in 0..n{s=nxt(s);let t=((s>>34)as f64/1000.0).to_string();total+=t.len()as i64;sum+=t.parse::<f64>().unwrap();}total+sum as i64}
struct Tree{left:Option<Box<Tree>>,right:Option<Box<Tree>>}
fn grow(d:i64)->Tree{if d==0{Tree{left:None,right:None}}else{Tree{left:Some(Box::new(grow(d-1))),right:Some(Box::new(grow(d-1)))}}}
fn size(t:&Tree)->i64{1+t.left.as_ref().map_or(0,|x|size(x))+t.right.as_ref().map_or(0,|x|size(x))}
fn split(n:i64)->i64{use std::fmt::Write;let mut s=17u64;let mut t=String::new();for _ in 0..n{s=nxt(s);write!(t,"{} ",s>>50).unwrap();}let mut total=0i64;for w in t.split(' '){total+=w.len()as i64*(total&3)+1;}total}
fn sorttext(n:usize)->i64{let mut v=Vec::new();let mut s=19u64;for _ in 0..n{s=nxt(s);v.push(format!("user{}",s>>40));}v.sort_unstable();v[n/2].len()as i64*1000+v[0].len()as i64}
fn run(k:i64)->i64{match k{0=>sieve(5000000),1=>mat(400),2=>sort(1000000),3=>hash(1000000),4=>text(2000000),5=>nbody(300000),6=>maxf(1000000),7=>collatz(300000),8=>words(1000000),9=>heap(300000),10=>floats(300000),11=>size(&grow(18)),12=>split(500000),_=>sorttext(200000)}}
fn main(){for k in 0..14{let mut best=1e300f64;let mut sum=0;for _ in 0..9{let a=Instant::now();sum=run(k);let d=a.elapsed().as_secs_f64()*1e3;if d<best{best=d}}println!("{}\n{}",sum,best);}}
