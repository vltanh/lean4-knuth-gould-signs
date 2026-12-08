#include <gmpxx.h>
#include <cmath>
#include <iostream>
#include <fstream>
#include <vector>
#include <iomanip>
#include <string>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){
 int N=argc>1?stoi(argv[1]):5000;
 ifstream in("delta_interval.txt"); mpz_class D,L,U; in>>D>>L>>U;
 if(!in || !(D>0 && L>0 && U>=L && U<D) || N<1) return 1;
 vector<mpz_class> low(N),high(N);
 low[0]=-U;high[0]=-L;
 long long ambiguous=0,n1=0,n2=0,other=0; int last_other=0;
 ofstream out("row_signs.csv");out<<"n,first,last,changes,ambiguous\n";
 ofstream sample("samples.csv");sample<<"n,k,sign,log_abs_scaled\n";sample<<setprecision(17);
 for(int n=1;n<=N;n++){
  if(n==2){low[1]=D-U;high[1]=D-L;}
  if(n>=3){low[n-1]=low[0];high[n-1]=high[0];}
  if(n>=2)for(int j=n-2;j>=0;j--){low[j]+=low[j+1];high[j]+=high[j+1];}
  int first=0,last=0,ch=0,amb=0;
  for(int j=0;j<n;j++){
   int sign=low[j]>0?1:high[j]<0?-1:0;
   if(!sign)amb++;
   else {if(last && last!=sign)ch++;if(!first)first=sign;last=sign;}
   if(n>=2 && (j==0 || j==n-1 || (n%100==0 && (j==n/5||j==2*n/5||j==3*n/5||j==4*n/5)))){
    if(sign){const auto &v=sign>0?low[j]:high[j];long exp;double mant=mpz_get_d_2exp(&exp,v.get_mpz_t());
      sample<<n<<','<<j+1<<','<<sign<<','<<(log(abs(mant))+(exp-5000)*log(2.0))<<'\n';}
   }
  }
  if(ch==1)n1++; else if(ch==2)n2++; else{other++;last_other=n;}
  ambiguous+=amb;
  out<<n<<','<<first<<','<<last<<','<<ch<<','<<amb<<'\n';
  if(n%1000==0) cerr<<"n="<<n<<", ambiguous="<<ambiguous<<", last row with other count="<<last_other<<'\n';
 }
 cout<<"rows: "<<N<<"; one="<<n1<<"; two="<<n2<<"; other="<<other<<"; last_other="<<last_other<<"; ambiguous="<<ambiguous<<'\n';
}
