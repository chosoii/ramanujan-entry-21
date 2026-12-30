#set document(title:"Ramanujan VII.21 | Review summary",author:"Alexander Smallwood (direction) and ChatGPT (research and writing)")
#let teal=rgb("#09685f")
#set page(paper:"us-letter",margin:0.85in)
#set text(font:"Libertinus Serif",size:11.7pt,fill:rgb("#172b40"))
#set par(leading:0.57em)
#show heading: set text(fill:teal,size:14pt)
#show link: set text(fill:teal)
#text(font:"DejaVu Sans",size:8pt,fill:teal,weight:"bold")[REQUEST FOR HISTORICAL REVIEW    /    SECOND NOTEBOOK    ·    VII.21    ·    PAGE 87]
#v(9pt)
#text(size:22pt,weight:"bold")[Reading Ramanujan’s binomial recursion]
#v(5pt)
#block(fill:rgb("#ebf5f2"),inset:10pt)[Do the superscripts $r, 2r, 3r$ in #link("https://ramanujan.sirinudi.org/Volumes/02/p0087.djvu")[the manuscript] denote successive derivative orders? Is there a published or unpublished explanation connecting these stages to the binomial sum in #link("https://mathweb.ucsd.edu/~revans/Chapter7.pdf#page=23")[Berndt and Evans (1983), (57)]?]
= The proposed reading
Set $0<x<1$, $p=x/(1+x)$, $u=n p$, $P_s=sum_(k>=1)(-1)^(k+1) k^s x^k$ and $D=d/(d z)$. Starting with $phi_1=phi$, read each step of order $r>=2$ as
$ phi_r = exp((n P_(r-1))/(r!) D^r) phi_(r-1). $
Ramanujan’s exponential test diagonalizes each factor. For $F(a)=log(1+x e^a)$ we have $F^((r)) (0)=P_(r-1)$ and $F'(0)=p$. The multiplier on $e^(a z)$ is therefore
$ exp(n(F(a)-F(0)-p a)) = sum_(k>=0) binom(n,k) x^k/(1+x)^n e^(a(k-u)). $
For complex $n$, use the real logarithm of $1+x$. The series converges locally uniformly for $abs(a)<log(1/x)$, so coefficient comparison recovers the result on every polynomial. At $z=u$ the stabilized value is the normalized sum of $phi(k)$.
= What is already known
Berndt and Evans prove (59) and observe that positive real $n$ works for polynomials when $p<1/2$. #link("https://doi.org/10.2298/AADM0902336L")[Luo (2009), (2.9)] gives the weighted powers via Apostol–Euler polynomials of order $-n$. Our question concerns the reading of the manuscript. Priority is unresolved.
= What the formal proofs check
For complex $n$, Lean checks the derivative series at each polynomial stage and the resulting weighted sum. For entire inputs, grouping by derivative order is justified if $abs(phi^((m)) (z)) <= C B^m$ with $C,B>=0$ and $x e^B<1$. The separate written-order theorem uses natural $n$. Even then, an entire Gaussian can make the first stage diverge.
#v(6pt)
#line(length:100%,stroke:0.5pt+teal)
#text(size:10pt)[Alexander Smallwood directed the project. OpenAI’s ChatGPT developed the proofs and wrote the materials. Anthropic’s Claude suggested the noninteger test. #link("https://github.com/chosoii/ramanujan-entry-21")[Paper, Lean files and sources] · #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0]]
