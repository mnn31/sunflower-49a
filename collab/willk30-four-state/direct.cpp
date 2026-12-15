// Independent exhaustive enumeration, high bit first. No merged subtrees or memoization.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
struct Node { int next[2]={0,0}; vector<int> tag; };
vector<Node> tree(2);
uint64_t tally[12][12][12]={};
void put(int lab,int x) {
    if(lab<0 || lab>=12 || x<0 || x>=1<<24) throw runtime_error("bad input");
    int i=1;
    for(int p=23;p>=0;p--){
        int bit=(x>>p)&1;
        if(!tree[i].next[bit]) {
            tree[i].next[bit]=int(tree.size());
            tree.emplace_back();
        }
        i=tree[i].next[bit];
    }
    for(auto k:tree[i].tag) if(lab==k) throw runtime_error("duplicate");
    tree[i].tag.push_back(lab);
}
void visit(int a,int b,int c,int n){
    if(!n){
        for(int i:tree[a].tag) for(int j:tree[b].tag) for(int k:tree[c].tag)
            ++tally[i][j][k];
        return;
    }
    const auto *x=tree[a].next,*y=tree[b].next,*z=tree[c].next;
    for(int i=0;i<2;i++) if(x[i])
    for(int j=0;j<2;j++) if(y[j])
    for(int k=0;k<2;k++) if(z[k] && (i&j)==(j&k) && (i&k)==(j&k))
        visit(x[i],y[j],z[k],n-1);
}
int main(){
    const char* files[]={"base.txt","edge-20.txt","edge-02.txt","edge-22.txt","edge-23.txt","edge-30.txt","edge-32.txt","edge-33.txt","edge-21.txt"};
    for(int g=0;g<9;g++){
        ifstream in(files[g]);
        int x;
        while(in>>x) put(g==0?x%4:g+3,g==0?x/4:x);
        if(!in.eof()) throw runtime_error("read failed");
    }
    visit(1,1,1,24);
    for(int i=0;i<12;i++) for(int j=0;j<12;j++) for(int k=0;k<12;k++)
        cout<<i<<" "<<j<<" "<<k<<" "<<tally[i][j][k]<<"\n";
}
