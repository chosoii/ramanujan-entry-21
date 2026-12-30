#set document(title: "Reading Ramanujan’s binomial recursion", author: "Alexander Smallwood (research direction) and OpenAI ChatGPT (research, writing and Lean proofs)")
#let ink=rgb("#172b40")
#let teal=rgb("#09685f")
#let tag(body)=text(font:"DejaVu Sans",size:8pt,weight:"bold",fill:teal,tracking:0.65pt,body)
#set page(paper:"us-letter",margin:(x:0.91in,top:0.91in,bottom:0.87in),header:context [#tag[MATHEMATICAL NOTE] #h(1fr) #tag[NOTEBOOK II   /   VII.21] #v(3pt)#line(length:100%,stroke:0.5pt+teal)],footer:context [#line(length:100%,stroke:0.4pt+teal) #v(3pt)#tag[ALEXANDER SMALLWOOD  ·  DIRECTION     /     CHATGPT  ·  RESEARCH AND WRITING] #h(1fr) #tag[#counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:12pt,fill:ink)
#set par(leading:0.58em,justify:true)
#show heading.where(level:1): set text(size:20pt,fill:ink)
#show heading.where(level:2): set text(size:13pt,fill:teal)
#show link: set text(fill:teal)
#let boxnote(b)=block(fill:rgb("#ebf5f2"),inset:11pt,width:100%,b)
#text(size:22pt,weight:"bold")[Reading Ramanujan’s binomial recursion]
#v(3pt)
#text(size:15pt,fill:teal)[Derivative orders, exponential substitution and convergence]
#v(10pt)
*Abstract.* Entry 21 in Chapter VII of Ramanujan’s second notebook gives a binomial sum and a sequence of functions. Berndt and Evans left the connection between them unexplained. Reading the handwritten superscripts as derivative orders, we obtain a product of differential operators. Ramanujan’s exponential test identifies its coefficients with centered binomial moments. This proves the polynomial identity and recovers the published analytic corollary when terms are collected by derivative order. We also prove convergence in the written order under a growth bound and exhibit failure even for an entire function. We extend the polynomial reading to complex exponents and relate it to known Apostol–Euler formulas.

= 1. Evidence on page 87
The manuscript #link("https://ramanujan.sirinudi.org/Volumes/02/p0087.djvu")[scan of page 87] shows consecutive orders $r, 2r, 3r$ in a series. Below it, Ramanujan suggests substituting $e^(a z)$ or following Chapter III, Entry 10. The corollary on the same page displays a second derivative. Together these clues motivate the following reading.
#align(center,image("Entry21.png",width:89%))
#text(size:9pt)[*Figure 1.* Detail of the recursion and proof hint, Notebook II, p. 87, from the TIFR facsimile via the Sirinudi archive [1]. Contrast adjusted. The superscripts have no modern derivative parentheses.]
#v(5pt)
The compact rendering in [2, p. 89] and [3, p. 174] places a function inside an exponential. Under ordinary powers, a constant input $phi=1$ becomes $exp(n P_1/2)$ at stage two. Under differentiation it stays constant, as averaging requires. The proof below gives a stronger check by testing every polynomial.
#boxnote[*Scope.* The manuscript supplies the proposed method. The argument here supplies explicit conventions for the notation and for the order of summation. Neither convention is attributed to Ramanujan as a documented definition.]
#pagebreak()
= 2. A proof from the exponential test
Fix an integer $n >= 1$ and $0<x<1$. Write $p=x/(1+x)$, $u=n p$, $w_k=binom(n,k)p^k (1-p)^(n-k)$ and $D=d/(d z)$. Hold $x$ fixed in all differentiations. In modern factorial notation set
$ P_s=sum_(k>=1)(-1)^(k+1) k^s x^k, quad c_r=(n P_(r-1))/(r!), quad phi_1=phi. $
Read the manuscript series for each $r>=2$ as
$ phi_r (z)=sum_(j>=0) c_r^j/(j!) D^(r j) phi_(r-1) (z). quad "(1)" $
#boxnote[*Theorem 1.* For any polynomial $phi$, the functions in (1) stabilize, and their eventual value satisfies
$ phi_infinity (z)=sum_(k=0)^n w_k phi(z+k-u). $
At $z=u$, multiplying by $(1+x)^n$ gives Entry 21.]
*Proof.* On a polynomial of degree $d$, derivatives of order above $d$ vanish. Each stage is finite and stages $r>d$ act as the identity. To treat all degrees simultaneously, apply (1) to $e^(a z)$ as a formal series in $a$. Each stage multiplies it by $exp(c_r a^r)$. At any fixed degree only finitely many stages contribute. Thus the multiplier is
$ H(a)=product_(r>=2) exp(c_r a^r)=exp(sum_(r>=2)c_r a^r). quad "(2)" $
For $a$ near zero, expand $F(a)=log(1+x e^a)$ in powers of $x e^a$. Local absolute convergence permits differentiation, giving $F^((r)) (0)=P_(r-1)$ for $r>=1$ and $F'(0)=p$. Hence
$ H(a) &= exp(n(F(a)-F(0)-p a)) &= e^(-u a) ((1+x e^a)/(1+x))^n = sum_(k=0)^n w_k e^((k-u)a). quad "(3)" $
Multiplying by $e^(a z)$ and comparing coefficients of $a^d/d!$ proves the claim for $z^d$. Linearity finishes the proof. #h(1fr) $square$
== Why the index shifts by one
The logarithmic expansion contributes a factor $1/k$. Differentiating $r$ times supplies $k^r$, leaving $k^(r-1)$. Thus $n P_(r-1)$ is exactly the order-$r$ cumulant of the binomial law. The missing first stage is already accounted for by the shift $u$.
#pagebreak()
= 3. What analyticity permits
There are two distinct limits. One collects all terms of the same derivative order before evaluating. The other evaluates each infinite series in (1) and only then takes the limit in $r$. They agree on polynomials. For analytic functions the distinction is essential.
== 3.1 Collecting terms by derivative order
Let $h_m$ be the coefficient of $a^m$ in (2). It is a finite sum over sequences with $sum_(r>=2) r j_r=m$. Equation (3) gives
$ h_m=sum_(sum_r r j_r=m) product_(r>=2) c_r^(j_r)/(j_r !) = 1/(m!) sum_(k=0)^n w_k (k-u)^m. quad "(4)" $
*Theorem 2.* Put $L=max(u,n-u)$. If $phi$ is holomorphic on $abs(z-u)<R$ with $R>L$, the series collected by derivative order converges absolutely and
$ sum_(m>=0) h_m phi^((m)) (u)=sum_(k=0)^n w_k phi(k). quad "(5)" $
*Proof.* Choose $L<s<R$ and let $M$ be the maximum modulus on the circle of radius $s$ about $u$. By (4) and Cauchy’s estimate, each summand is bounded in modulus by $M(L/s)^m$. Substitute (4), interchange the finite sum with the Taylor series and evaluate at each $k$. #h(1fr) $square$

The right side of (4) and formula (5) appear in Berndt and Evans [2, eq. (59)] and Berndt [3, eq. (21.3)]. The point here is the equality with the coefficients generated by (1). Absolute convergence *after* collecting terms does not authorize arbitrary rearrangement beforehand.
== 3.2 A larger domain by analytic continuation
Suppose $phi$ is holomorphic on an open neighborhood $U$ of the real segment $[0,n]$. Introduce a scale $t$ and define
$ G(t)=sum_(k=0)^n w_k phi(u+t(k-u)). $
This is holomorphic on the open set of $t$ for which all arguments belong to $U$. That set contains the whole interval $[0,1]$. Near zero, Taylor expansion gives $G(t)=sum_(m>=0) h_m phi^((m)) (u)t^m$. The finite expression therefore continues the germ uniquely along the interval to $G(1)$, the required average.
#boxnote[*Example.* With $n=3$, $x=1/2$, $u=1$ and $phi(z)=1/(1+4(z-1)^2)$, the $k=3$ term has a pole at $t=i/4$ shared by no other term. The series at zero cannot reach 1, yet continuation along the real interval gives $G(1)=421/765$ by direct evaluation of the four weights.]
#pagebreak()
= 4. Convergence in the written order
Let $rho=sqrt(log^2(1/x)+pi^2)$. This is the distance from zero to the nearest zero of $1+x e^a$, since its zeros are $log(1/x)+(2j+1)pi i$ for integer $j$. The branch of $F$ from page 2 is analytic in the open disk of radius $rho$. At the nearest zeros its derivative has poles, so its Taylor radius is exactly $rho$.
#boxnote[*Theorem 3.* Suppose $phi$ is entire and $abs(phi^((m)) (u))<=C B^m$ for every $m>=0$, with $C>0$ and $0<B<rho$. Then all stages of (1) exist as entire functions. They converge locally uniformly to the translate average of Theorem 1. In particular the ordinary recursive limit at $u$ satisfies Entry 21.]
*Proof.* Taylor expansion about $u$ yields, for all $z$,
$ abs(phi^((m)) (z)) <= C B^m exp(B abs(z-u)). $
After expanding stages 2 through $N$, a term indexed by $j_2,...,j_N$ contains the derivative of order $sum_r r j_r$. Summing the absolute bounds on $abs(z-u)<=A$ gives
$ C e^(B A) product_(r=2)^N sum_(j>=0) (abs(c_r) B^r)^j/(j!) <= C e^(B A) exp(sum_(r>=2) abs(c_r) B^r) < infinity. $
The last sum converges by the radius of $F$. The same bound for derivatives of order $ell$ gains only a factor $B^ell$, justifying differentiation at each stage. The absolute majorant over all finite-support index sequences is finite, so the tails tend uniformly to zero on each disk. Collecting by total order is now legitimate. Equation (4) and Taylor expansion at $z$ give $sum_k w_k phi(z+k-u)$. #h(1fr) $square$

For example, this includes finite sums of $e^(a z)$ with $abs(a)<rho$. The bound is sufficient. No necessity or boundary claim is made.
== An entire counterexample
Take $phi(z)=exp(lambda (z-u)^2)$ with $lambda>0$. Since $c_2=n p(1-p)/2>0$, the very first stage at $u$ requires
$ phi_2 (u)=sum_(j>=0) binom(2j,j) (lambda c_2)^j. $
As $binom(2j,j) tilde.op 4^j/sqrt(pi j)$ by Stirling’s formula, this diverges for $4 lambda c_2 >= 1$. With $n=3$, $x=1/2$, $lambda=1$, we have $c_2=1/3$. The grouped answer is the finite number $(8e+12+6e+e^4)/27$ by Theorem 2. Thus even an infinite Taylor radius cannot guarantee the written recursion converges.
#pagebreak()
= 5. Real and complex exponents
Berndt and Evans [2, p. 90] already state that (59) holds for positive real $n$ and polynomial input when $p<1/2$. Their question about more general conditions motivates the following formulation. Throughout this section $0<x<1$, equivalently $0<p<1/2$, and $n in CC$. Keep $p,u,P_s,c_r$ from §2. Use $(1+x)^n=exp(n log(1+x))$ with the real logarithm. Put
$ b_0=1, quad b_(k+1)=b_k x (n-k)/(k+1), quad w_k=b_k/(1+x)^n. $
These weights sum to one by the generalized binomial theorem [6]. They can be signed or complex. For example, at $n=-1$ they are $(1+x)(-x)^k$.
#boxnote[*Theorem 4.* For every complex polynomial $phi$ of degree $d$ and every $z in CC$, the recursion (1) stabilizes after all orders through $d$ have been applied, with
$ phi_infinity (z)=sum_(k>=0) w_k phi(z+k-u). quad "(6)" $
In particular $sum_(k>=0)b_k phi(k)=(1+x)^n phi_infinity (u)$.]
*Proof.* Apart from terminating cases, $abs(b_(k+1)/b_k) -> x$. Thus any fixed polynomial factor preserves absolute convergence. For $abs(a)<log(1/x)$ the series below and all fixed derivatives converge locally uniformly by the same test on smaller closed disks. With $F$ as in §2, [6] gives
$ sum_(k>=0)w_k e^(a(z+k-u)) = e^(a z) exp(n(F(a)-F(0)-p a)). $
Here the logarithm is defined by its series in $x e^a$ and agrees with the real value at zero. The right side is exactly the exponential test (2) times $e^(a z)$. Equating Taylor coefficients proves (6) on monomials, hence on polynomials. #h(1fr) $square$
== A second proof used in Lean
Write $M_m (n,t)=sum_k w_k (n) (k+t)^m$. Shifting the index gives $k w_k (n)=n p w_(k-1) (n-1)$ for $k>=1$, so
$ M_(m+1) (n,t)=t M_m (n,t)+n p M_m (n-1,t+1). $
Starting at $M_0=1$, this proves polynomial dependence on $n$ for any polynomial shift $t=t(n)$. Each fixed stage coefficient is polynomial in $n$ as well. For $t=-n p$, equality with $m! h_m$ on all natural numbers therefore suffices. This argument uses polynomial uniqueness. The natural numbers have no finite accumulation point.
#pagebreak()
= 6. Analytic scope and prior work
#boxnote[*Theorem 5.* Let $n,z in CC$ and $0<x<1$. Suppose $phi$ is entire and $abs(phi^((m)) (z)) <= C B^m$ for all $m>=0$, where $C,B>=0$ and $x e^B < 1$. Then
$ sum_(m>=0) h_m phi^((m)) (z)=sum_(k>=0)w_k phi(z+k-u). $
Both series converge absolutely. The coefficients $h_m$ refer to grouping by total derivative order.]
*Proof.* By (6) applied to shifted powers, $m! h_m=sum_k w_k (k-u)^m$. After substitution the sum of absolute values is bounded by
$ C sum_k abs(w_k) exp(B abs(k-u)) <= C e^(B abs(u)) sum_k abs(w_k) e^(B k). $
The last sum terminates or has limiting ratio $x e^B<1$. Interchange the sums and apply Taylor’s theorem at $z$ to finish. #h(1fr) $square$

*Why a bound matters.* For $n=-1$ and $phi(y)=e^(B y)$ with $B=log(1/x)$, each weighted sample has the same nonzero modulus at fixed $z$. Thus the sampling series fails even though the input is entire. This example rules out a universal closed endpoint. Theorem 5 does not assert that every individual input needs this bound or establish a complex-parameter analogue of the written-order limit in §4.
== Relationship to Apostol–Euler polynomials
Luo [7, Definition 1.3 and equation (2.9)] uses the generating function
$ (2/(1+lambda e^a))^alpha e^(t a)
   = sum_(m>=0) cal(E)_m^((alpha)) (t;lambda) a^m/(m!). $
Take $alpha=-n$, $lambda=x$ and $t=z-u$. Comparing at zero gives
$ sum_(k>=0) w_k (k+z-u)^m
    = (2/(1+x))^n cal(E)_m^((-n)) (z-u;x). $
Indeed $(-n)_k (-x)^k/k! = b_k$ for the rising factorial. For the shifts excluded in Luo’s zeta notation, both sides here are polynomials in the shift, giving the same identity by continuation. We use only the convergent expansion inside $0<x<1$.

This is direct prior work for the weighted powers. The question left for historical review is whether the sequence of derivative orders in (1) was previously identified with this multiplier for VII.21.

#pagebreak()
= 7. Literature and attribution
*What the sources establish.* Ramanujan gives the series and the exponential test in [1]. Berndt and Evans [2] explicitly separate the unexplained recursion from the binomial average, which they take as a definition. Their equation (59) proves the analytic expansion using centered moments. Berndt repeats that treatment in [3]. These two accounts are related evidence, not independent discoveries.

Yu [4] generalizes the asymptotic analysis in Chapter III, Entry 10, including binomial examples. His large-parameter problem differs from identifying the recursion for a fixed $n$. Exponentials of differential operators built from cumulants are standard. For example, [5] gives a related formal expansion for densities with the derivative sign appropriate to that setting.
== Search scope and limitations
The public search covered variants of “Chapter 7” and “Chapter VII” with “Entry 21,” the 1983 article title, the editors’ wording, and terms including binomial expectation, cumulants, umbral calculus, Bernstein polynomials and corrections. Searches included results targeting arXiv, MathOverflow, Springer, AMS and zbMATH. The primary comparison was between the manuscript and the two published treatments.

No source located explicitly identifies the handwritten orders $r,2r,3r$ with successive derivative orders and derives (1)–(3) for this entry. Public indexing of formulas is incomplete. An OpenAlex query was rate-limited. The repository records a partial zbMATH and citation search. Unpublished communications were outside the search. Priority remains undetermined.
== References and primary material
#set text(size:10pt)
#let ref(n,b)=block(inset:(left:22pt),above:6pt,below:6pt,[#place(top+left,dx:-22pt)[#text(fill:teal)[\[#n\]]]#b])
#ref(1)[S. Ramanujan. #link("https://ramanujan.sirinudi.org/html/unpublished_notebooks.html")[*Notebooks of Srinivasa Ramanujan*], facsimile, Tata Institute of Fundamental Research, Bombay, 1957. Second notebook, Ch. VII, p. 87, Entry 21. #link("https://ramanujan.sirinudi.org/Volumes/02/p0087.djvu")[Individual DjVu scan].]
#ref(2)[B. C. Berndt and R. J. Evans. #link("https://mathweb.ucsd.edu/~revans/Chapter7.pdf#page=23")[Chapter 7 of Ramanujan’s second notebook]. _Proc. Indian Acad. Sci. (Math. Sci.)_ *92* (1983), 67–96. See pp. 89–90, equations (57)–(59).]
#ref(3)[B. C. Berndt. #link("https://sites.math.rutgers.edu/~zeilberg/akherim/berndt1985.pdf#page=184")[_Ramanujan’s Notebooks_, Part I]. Springer, 1985, pp. 173–174, equations (21.1)–(21.3).]
#ref(4)[Y. Yu. #link("https://doi.org/10.1007/s11139-009-9169-x")[On an asymptotic series of Ramanujan]. _Ramanujan Journal_ *20* (2009), 179–188.]
#ref(5)[E. Benhamou. #link("https://www.scienpress.com/uploadfiles/article_edgeworth.pdf")[Gram Charlier and Edgeworth expansion for sample variance]. Online manuscript, §2, equations (2.2)–(2.5).]
#ref(6)[NIST Digital Library of Mathematical Functions. #link("https://dlmf.nist.gov/4.6.E7")[§4.6, equation (4.6.7)], generalized binomial expansion.]
#ref(7)[Q.-M. Luo. #link("https://doi.org/10.2298/AADM0902336L")[Some formulas for Apostol-Euler polynomials associated with Hurwitz zeta function at rational arguments]. _Appl. Anal. Discrete Math._ *3* (2009), 336–346, esp. pp. 338–339.]
#boxnote[Alexander Smallwood initiated and directed the project. OpenAI’s ChatGPT conducted the research, wrote the note and developed the Lean proofs. A review by Anthropic’s Claude suggested testing noninteger parameters. Independent scholarly review is pending. #link("https://github.com/chosoii/ramanujan-entry-21")[Code and verification record]. Original text under #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0], excluding the facsimile and third-party material.]
