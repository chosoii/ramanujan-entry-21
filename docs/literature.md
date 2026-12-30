# Literature and priority review

Updated 29 December 2026. This supplements the search described in the draft PDF.

**Finding.** No source identified in this review explicitly interprets the superscripts in VII.21 as derivative orders and proves the resulting sequence of operators equals binomial averaging. Priority is unresolved. The exponential substitution belongs to Ramanujan. Berndt and Evans already proved the centered-moment expansion. General cumulant expansions and their use in differential operators are established techniques.

## Primary comparison

1. [Notebook II, printed page 87, Entry 21](https://ramanujan.sirinudi.org/Volumes/02/p0087.djvu) ([archive index](https://ramanujan.sirinudi.org/html/unpublished_notebooks.html)). See the manuscript detail in the paper. The use of a separate variable z, the orders r, 2r, 3r and the proposed exponential test motivate the derivative reading. This remains an interpretation. The proof uses the binomial indexing of the published sum.
2. B. C. Berndt and R. J. Evans, [Chapter 7 of Ramanujan’s second notebook](https://mathweb.ucsd.edu/~revans/Chapter7.pdf#page=23), 1983, pp. 89–90, equations (57)–(59), [DOI](https://doi.org/10.1007/BF02863011), [Zbl 0537.10023](https://zbmath.org/0537.10023). The authors acknowledge the problem connecting the recursion to (57). Their proof of (59) directly expands around the mean.
3. B. C. Berndt, [Ramanujan’s Notebooks, Part I](https://sites.math.rutgers.edu/~zeilberg/akherim/berndt1985.pdf#page=184), 1985, pp. 173–174, [Zbl 0555.10001](https://zbmath.org/0555.10001). Equations (21.1)–(21.3) give substantially the same treatment. Do not count the book as independent confirmation.

## Forward citations to the article

The [OpenCitations query](https://api.opencitations.net/index/v2/citations/doi:10.1007/BF02863011) returned five records. Crossref reported five citing works on the same date. We matched DOI metadata. These are article-level references, not five papers about Entry 21. Only metadata or indexed summaries were screened for these five works.

| Year | Citing work | Relevance |
|---|---|---|
| 1985 | [Berndt, Remarks on some of Ramanujan’s number theoretical discoveries found in his second notebook](https://doi.org/10.1007/BFb0075749) | Closest title. The [Zbl 0555.10002 summary](https://zbmath.org/0555.10002) describes a survey without proofs. Full text remains worth checking for remarks. |
| 1988 | [A series for ζ(s)](https://doi.org/10.1017/S0013091500003321) | Zeta function |
| 2004 | [On the asymptotic behavior of the Laurent coefficients of a class of Dirichlet series](https://doi.org/10.1007/BF02941522) | Laurent coefficients |
| 2010 | [Asymptotic estimates for Stieltjes constants, a probabilistic approach](https://doi.org/10.1098/rspa.2010.0397) | Probability methods merit a secondary check |
| 2018 | [Harmonic numbers, harmonic series and zeta function](https://doi.org/10.1515/mjpaa-2018-0012) | Zeta function |

## Independent subject searches

[Search strings](searches.csv) and [deduplicated bibliographic hits](screening.csv) record 13 queries of the [zbMATH Open search API](https://api.zbmath.org/v1/document/_search). The inventory has 107 distinct records, including tangential hits. A title screen and selective checks of summaries are not a full-text review. Reproduce with the CSV query as search_string and results_per_page=100. Index coverage and hit counts may change.

- [Yu (2009), On an asymptotic series of Ramanujan](https://doi.org/10.1007/s11139-009-9169-x), concerns III.10 and distributions including the binomial. It develops large-parameter asymptotics. The present problem concerns an exact fixed-n factorization.
- [Zbl 0545.10036](https://zbmath.org/0545.10036), Binomial expected values of arithmetical functions II, studies transfer of asymptotics. The shared binomial weights do not by themselves resolve the manuscript.
- [Benhamou, Gram Charlier and Edgeworth expansion for sample variance](https://www.scienpress.com/uploadfiles/article_edgeworth.pdf), equations (2.2)–(2.5), illustrates the pre-existing formal cumulant-operator method applied to densities.

## Limits on any novelty claim

A search keyed to the 1983 article misses authors who cite only the book, the notebooks, or equivalent methods under other names. OpenAlex was rate-limited. Semantic Scholar did not supply a usable citation list. No comprehensive MathSciNet search, non-English full-text search, private correspondence check or expert review was completed. Search the full books and citation trail, and ask a specialist about unpublished corrections before making a claim of priority. No external correspondence was sent.

## Follow-up search on nonintegral parameters

**The complex weighted-power formula has a direct precedent.** The normalized recursion remains the subject of the historical question. These references should be considered alongside the article-level search above.

1. [Berndt and Evans (1983), p. 90](https://mathweb.ucsd.edu/~revans/Chapter7.pdf#page=24). After (59) they explicitly allow positive real n for polynomial input when p < 1/2, and ask about more general conditions. In our variables x = p/(1−p). The claim there concerns the corollary. It does not supply a derivation from the handwritten stages.
2. [DLMF §4.6.7](https://dlmf.nist.gov/4.6.E7). Newton’s expansion holds for arbitrary complex exponent on the open unit disk. This gives the normalization and the locally analytic exponential test. The formal proof instead derives the normalization from the differential equation for the mass.
3. [Q.-M. Luo (2009), pp. 338–339, Definition 1.3 and Theorem 2.1](https://pefmath.etf.bg.ac.rs/vol3num2/AADM-Vol3-No2-336-346.pdf#page=4), [DOI](https://doi.org/10.2298/AADM0902336L). Use the positive-power coefficient line of (2.9). Put α = −n, λ = x, a = z−np and use m for Luo’s polynomial index. The rising factorial times the signed power divided by k! becomes binom(n,k)x^k. Multiply the Apostol–Euler polynomial by (2/(1+x))^n for our normalized result. On 0 < x < 1 the sums converge absolutely. Polynomiality in a removes the excluded shifts in the zeta notation. We do not use the printed negative-power line or an endpoint assertion. Linearity gives arbitrary polynomial input. This is substantial overlap regardless of whether Luo mentions the notebooks.
4. [M. Skorski, Handy formulas for binomial moments](https://vmsta.org/journal/VMSTA/article/308/read). The introduction and discussion of factorial moments give background on the classical finite binomial moment problem and earlier recurrence formulas. Those methods alone would not establish a particular transcription of VII.21.

Additional public searches combined “Entry 21”, “Chapter VII”, “Berndt and Evans”, “(59)”, “binomial”, “derivative”, “cumulant”, “Apostol-Euler” and “Ramanujan” with separate searches for complex-order Apostol–Euler polynomials, Hurwitz–Lerch expansions, fractional differences and umbral convolution powers. Following the generating function rather than the entry number located Luo. These were targeted web and full-text checks, separate from the earlier CSV inventory. No explicit earlier interpretation of the handwritten stages was located. This does not establish priority for the interpretation, the convergence estimates or the formalization.
