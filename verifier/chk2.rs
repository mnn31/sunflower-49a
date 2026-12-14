// Checker 2 (Rust), written independently of chk1.c, with a different algorithm (no trie, no simultaneous descent).
// Property checked: for all A,B,C in F (repeats allowed): A&B == A&C == B&C  =>  A==B==C.
// For each fixed A every other set S is split into (trace = S&A, rest = S&!A).  For S,S' != A:
//   (A,S,S') has equal pairwise intersections  <=>  trace(S)==trace(S') and rest(S)&rest(S')==0   (then S&S' = trace)
//   S==S':  rest(S)==0, i.e. S is a proper subset of A            [triple (S,S,A)]
//   and for the triple (A,A,S): trace(S)==A, i.e. A is a proper subset of S.
// So for each A: hash the other sets by trace; inside each trace group look for a member with empty rest or two members with
// disjoint rests; and report any group whose trace equals A.  Groups larger than 48 use a subset (zeta) transform over the
// points outside A instead of pairwise tests.
// Usage: chk2 file nbits portL portR
use std::env; use std::fs; use std::process;
fn main(){
    let a: Vec<String> = env::args().collect();
    if a.len()<5 { eprintln!("usage: chk2 file nbits portL portR"); process::exit(2); }
    let nb: u32 = a[2].parse().unwrap(); let pl: u32=a[3].parse().unwrap(); let pr: u32=a[4].parse().unwrap();
    assert!(nb<=32);
    let txt=fs::read_to_string(&a[1]).unwrap();
    let mut f: Vec<u64> = txt.split_whitespace().map(|t| t.parse::<u64>().unwrap()).collect();
    let n=f.len(); f.sort_unstable();
    let dups = f.windows(2).filter(|w| w[0]==w[1]).count();
    let oob = f.iter().filter(|&&x| (x>>nb)!=0).count();
    println!("sets={} nbits={} duplicates={} out_of_range={}", n, nb, dups, oob);
    if dups>0 || oob>0 { println!("RESULT: FAIL (bad input)"); process::exit(1); }
    let full: u64 = (1u64<<nb)-1;
    let hb: u32 = 20; let hsize=1usize<<hb;
    let mut hkey=vec![0u64; hsize]; let mut hgen=vec![0u32; hsize]; let mut hhead=vec![0u32; hsize];
    let mut next=vec![u32::MAX; n]; let mut heads: Vec<usize>=Vec::new(); let mut rests: Vec<u64>=Vec::new();
    let mut viol: u64 = 0; let mut witness=(0u64,0u64,0u64);
    let mut big_groups: u64=0; let mut pair_tests: u64=0; let mut groups2: u64=0;
    let mut has: Vec<bool>=Vec::new();
    for ia in 0..n {
        let sa=f[ia]; let gen=(ia as u32)+1; heads.clear();
        for is in 0..n { if is==ia { continue; }
            let t=f[is] & sa;
            let mut h=((t.wrapping_mul(0x9E3779B97F4A7C15))>>(64-hb)) as usize;
            loop {
                if hgen[h]!=gen { hgen[h]=gen; hkey[h]=t; hhead[h]=is as u32; next[is]=u32::MAX; heads.push(h); break; }
                if hkey[h]==t { next[is]=hhead[h]; hhead[h]=is as u32; break; }
                h=(h+1)&(hsize-1);
            }
        }
        let out = full & !sa; let ob = out.count_ones();
        for &h in &heads {
            let t=hkey[h];
            rests.clear(); let mut i=hhead[h];
            while i!=u32::MAX { rests.push(f[i as usize] & !sa); i=next[i as usize]; }
            if t==sa { viol+=1; witness=(sa,sa,t|rests[0]); }                 // A proper subset of S
            for &r in &rests { if r==0 { viol+=1; witness=(t,t,sa); } }          // S proper subset of A
            let gl=rests.len();
            if gl>=2 { groups2+=1;
                if gl<=48 || ob>24 {
                    for x in 0..gl { for y in (x+1)..gl { pair_tests+=1; if rests[x] & rests[y] == 0 { viol+=1; witness=(sa,t|rests[x],t|rests[y]); } } }
                } else {
                    big_groups+=1;
                    // compress the outside points
                    let mut pos=[0u32;64]; let mut k=0; for b in 0..nb { if (out>>b)&1==1 { pos[b as usize]=k; k+=1; } }
                    let size=1usize<<ob; has.clear(); has.resize(size,false);
                    let comp=|r:u64| -> usize { let mut c=0usize; let mut m=r; while m!=0 { let b=m.trailing_zeros(); c|=1usize<<pos[b as usize]; m&=m-1; } c };
                    for &r in &rests { has[comp(r)]=true; }
                    for b in 0..ob { let bit=1usize<<b; for m in 0..size { if m & bit !=0 && has[m ^ bit] { has[m]=true; } } }
                    let om=size-1;
                    for &r in &rests { let c=comp(r); if has[om & !c] { viol+=1; witness=(sa,t|r,0); } }
                }
            }
        }
    }
    let mut np=[[0u64;2];2];
    for &s in &f { np[((s>>pl)&1) as usize][((s>>pr)&1) as usize]+=1; }
    println!("trace_groups_with_2+_members={} pairwise_tests={} zeta_groups={}", groups2, pair_tests, big_groups);
    println!("ports L={} R={}: N00={} N01={} N10={} N11={}", pl, pr, np[0][0], np[0][1], np[1][0], np[1][1]);
    if viol>0 { println!("violations_found={} witness: {} {} {}", viol, witness.0, witness.1, witness.2); println!("RESULT: FAIL"); process::exit(1); }
    println!("RESULT: PASS (strongly 3-sunflower-free, hence Sperner)");
}
