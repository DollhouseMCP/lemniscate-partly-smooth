# Restricted-denominator approximation to the lemniscate period

Let $\Omega=2\int_0^1(1-t^4)^{-1/2}\,dt$ and let $s_S(n)=\prod_{\ell\in S}\ell^{v_\ell(n)}$ be the part of a positive integer $n$ supported on a finite set of primes $S$. All the lower bounds below hold above a denominator threshold that may depend on the chosen parameters. Denominators are counted as written.

## Theorems formalized in Lean 4

| Milestone | Scope | New endpoints | Total |
| --- | --- | ---: | ---: |
| 2 | For $q=c2^n$ with $1\le c\le q^\delta$, $0\le\delta<1$, and $\nu>1+\delta$, the error $\lvert\Omega-p/q\rvert$ exceeds $q^{-\nu}$. The pure-dyadic bound gives $\mu_2(\Omega)=1$ and $v_2(\Omega)=0$. | 4 | 4 |
| 3 | The partly smooth and pure-power bounds extend to every integer base $b\ge2$, with $0\le\delta\le1$ in the partly smooth bound. The finite-$S$ denominator bound is $\lvert\Omega-p/q\rvert>s_S(q)q^{-2-\varepsilon}$ for every $\varepsilon>0$ and all integers $p$. For $S$-smooth $q$ this gives exponent $1+\varepsilon$. The fixed-base exponents and, when $S$ contains a prime, the $S$-smooth exponents are $1$ and $0$. | 8 | 12 |
| 4 | For every finite $S$, $\varepsilon>0$, and $p\ne0$, the two-sided bound is $\lvert\Omega-p/q\rvert>s_S(\lvert p\rvert)s_S(q)q^{-2-\varepsilon}$. If both $\lvert p\rvert$ and $q$ are $S$-smooth, the error exceeds $q^{-\varepsilon}$. | 3 | 15 |
| 5A | Formalizes all paper corollaries, including digit runs, periodic words, Yu’s equal-block estimate, continued-fraction smooth-content decay, and mixed-radix runs. Extends denominator Ridout to rational affine images and two-sided and $S$-unit Ridout to nonzero rational multiples, including the half-period. | 19 | 34 |
| 5C | Extends two-sided and fixed-base bounds to $1/\Omega$. Bounds the next partial quotient jointly with both smooth factors of convergents. Proves divergence of fixed $S$-unit linear forms and shows that the supremum of approximation exponents for written $S$-unit ratios is zero when $S$ contains a prime. Excludes lower and upper mechanical tails for both numbers in every base. | 15 | 49 |

The Milestone 4 endpoints are [`omega_twosided_ridout_reduced`](LemniscateDyadic/TwoSided.lean) for coprime pairs, `omega_twosided_ridout_nonzero` for all nonzero numerators including unreduced fractions, and `omega_S_unit_ridout` for the pure $S$-unit bound. The [axiom audit](Axioms.lean) covers all 49 public endpoints.

## Mathematical sources

The proof uses G. V. Chudnovsky’s elliptic interpolation minor from *The irrationality exponent of the lemniscate period* ([arXiv:2610.26539v1](https://arxiv.org/abs/2610.26539v1)). The [fetch script](scripts/fetch_chudnovsky.sh) installs the pinned snapshot at `vendor/chudnovsky` and verifies its `SOURCE-MANIFEST.json` and frozen files.

Yin-Kai Yu’s *Ridout's theorem for $\pi$* ([arXiv:2612.11441v1, §§2–4](https://arxiv.org/html/2612.11441v1#S2)) already uses two row decompositions of one cleared minor, numerator tags of the form `(Taylor order, additive degree)`, and a subsequence of normalized valuation profiles for $\pi$. Milestone 4 transfers these mechanisms to Chudnovsky’s actual elliptic interpolation minor for $\Omega$. It proves the elliptic cap on low-weight labels, the Bézout argument for combining prime-power divisibility and unscaling the minor, and the analytic collision bound for $U>1$, where $U$ is the total valuation weight.

The [paper](paper/dyadic-lemniscate.pdf) is by Mick Darling, Dollhouse Research. Lean verifies Corollary 4 for every base and its dyadic specialization and Section 8.2 uniformly in both block positions. The equal-block argument follows Yu, §5.2. [Corollary proofs](LemniscateDyadic/Corollaries.lean) · [Yu, §5.2](https://arxiv.org/html/2612.11441v1#S5.SS2)

The corollaries also cover $\log s_S(q_k)/\log q_k\to0$ and $v_\ell(q_k)/\log q_k\to0$ for Mathlib’s simple continued-fraction convergents and sublogarithmic zero and maximal-digit runs for unbounded mixed radices with a subpower cofactor. The affine proofs give the finite-$S$, pure smooth, and fixed-base bounds for $u\Omega+v$ and the two-sided and $S$-unit bounds for $u\Omega$ for any nonzero rational $u$. The half-period theorem spells out the integral without the factor of two. [Affine and rational-multiple proofs](LemniscateDyadic/Affine.lean)

For $1/\Omega$, the pure-base irrationality exponent is $1$, and equal blocks satisfy the same separation inequality as for $\Omega$. For the convergents of $\Omega$, the stronger consecutive-denominator bound is $q_{k+1}s_S(|p_k|)s_S(q_k)<q_k^{1+\varepsilon}$ eventually. The supremum of real $\nu$ for which $|\Omega-u/v|<v^{-\nu}$ holds for positive $S$-units $u,v$ with arbitrarily large written denominators $v$ is zero when $S$ contains a prime. See `omega_S_unit_approximation_exponent_zero`. The Sturmian obstruction applies at every tail offset, for both rounding conventions and every irrational slope in $(0,1)$. [Reciprocal](LemniscateDyadic/Reciprocal.lean) · [Convergents](LemniscateDyadic/ConvergentDecay.lean) · [S-units](LemniscateDyadic/SUnits.lean) · [Sturmian words](LemniscateDyadic/Sturmian.lean)

Build the [TeX source](paper/dyadic-lemniscate.tex) with `tectonic paper/dyadic-lemniscate.tex`.

## Verification

The formalization and review used Dollhouse multi-agent orchestration across multiple AI providers (OpenAI Codex, Anthropic Claude, and Google Antigravity). The review used Dollhouse expert ensembles, including the adversarial Paper-to-Lean alignment ensemble `lean4-paper-alignment-redteam` alongside `diophantine-transcendence-referee`, `diophantine-restricted-base-audit`, `lean4-formalization-auditor`, `lean4-statement-and-axiom-audit`, and `research-claims-fact-checker`.

Mathematical verification of the formal theorems rests on the Lean 4 kernel and pinned, unmodified upstream dependencies. The Milestone 5C audit covered 64 declarations, including all 49 public endpoints, with exactly the standard axioms `[propext, Classical.choice, Quot.sound]` and zero `sorry`. Verification matched all 989 of 989 frozen Chudnovsky files to the pinned manifest. `lean4export` exported the endpoints and their dependencies for external kernel replay with Nanoda.

### Milestone 5A local verification

Pinned Nanoda checked 123,842 declarations with zero errors. The local export SHA-256 is `0e953da9e57f86ffe5adcf4b9cd09b2966858e29f92ffbdb02f409f08c31af9e`. [Local replay receipt](validation/milestone5a-lean4.txt)

### Milestone 5C local verification

The [local replay receipt](validation/milestone5c-gem2-gem3-lean4.txt) records 5,846 Lake jobs and 64 audited declarations, including all 49 public endpoints. Pinned Nanoda checked 123,906 declarations with zero errors and exited with code 0.

## Hosted GitHub Actions

| Milestone | Proof head | Hosted checkout | Run | Lean jobs | Audited / endpoints | Nanoda declarations / errors | Export SHA-256 |
| --- | --- | --- | --- | ---: | ---: | ---: | --- |
| 2 | [`7bd136a2`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/7bd136a2e5a53a62c26ddc6735601daaed0b83b3) | [`7bd136a2`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/7bd136a2e5a53a62c26ddc6735601daaed0b83b3) | [#48154128787](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48154128787) | 5,820 | 19 / 4 | 123,217 / 0 | `5dfb5d7e604199335de566f91ab59d5b82256875b13e068fc170e3a300275e80` |
| 3 | [`58c0354c`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/58c0354c99a65a8ef858ec884b2c4020fafb6773) | [`8a34ead`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/8a34eade04bd6a3c0e01735ec64745788d3bc4f6) | [#48196098578](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48196098578) | 5,822 | 27 / 12 | 123,290 / 0 | `a31dca316dc7373b0516cb541ebe3b7997ee291009f5f4b4c1442d726ecf20f7` |
| 4 | [`958bccf3`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/958bccf335674f095e4c6372db1e34c8d8e0f619) | [`809ede4`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/809ede4809c7d77695530748dfc47ddaf1788190) | [#48207503846](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48207503846) | 5,826 | 30 / 15 | 123,485 / 0 | `d4ef4fc9060c66de6e15e7871e2b8877e3280525660101df89f9d52439cb944d` |
| 5A | `58f1e4c5` | `7c5004d` | [#48271572907](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48271572907) ([job 148190482671](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48271572907/job/148190482671)) | 5,842 | 49 / 34 | 123,842 / 0 | `5a18214ac522cb41c3859e1fd4ce5bcf35896bf5954fb1e7ca41c43ec4e7fac2` |
| 5C | `65124f73` | `36788bb` | [#48289997606](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48289997606) ([job 148254643078](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48289997606/job/148254643078)) | 5,846 | 64 / 49 | 123,906 / 0 | `a19d077435162937bfab40fd3ef38d7f7cf9218925d30b2c68b6748ac82e5f84` |

The Milestone 3 and 4 hosted checkouts were GitHub test merges. Each had zero file diff against its listed proof head. Milestone 5A ran on GitHub test merge `7c5004d` for PR head `881947a8`, whose proof and replay configuration matches `58f1e4c5`. Milestone 5C ran on test merge `36788bb`, merging PR head `7d68ce9e` into `62f19f9d`. The hosted job verified the exact standard axiom set for all 64 audited declarations and matched all 989 frozen Chudnovsky files. Nanoda exited with code 0.

### Local replay

| Milestone | Local export SHA-256 | Validation record |
| --- | --- | --- |
| 2 | `5dfb5d7e604199335de566f91ab59d5b82256875b13e068fc170e3a300275e80` | [Local receipt](validation/dyadic-lean4.txt) |
| 3 | `0a6a610b0f180709e958d1e4e962687049add92c075c93e0ee2c79f6ecf821b4` | [Local receipt](validation/milestone3-lean4.txt) |
| 4 | `09f28d279f197939e808b6dd862113b00e41731f0de12c4f1d55913e1567c907` | [Local receipt](validation/milestone4-lean4.txt) |
| 5A | `0e953da9e57f86ffe5adcf4b9cd09b2966858e29f92ffbdb02f409f08c31af9e` | [Local receipt](validation/milestone5a-lean4.txt) |
| 5C | `6bbf496d0d186f0cf584e97e284cc6ae9111be8e060c86eeaee087361acc5429` | [Local receipt](validation/milestone5c-gem2-gem3-lean4.txt) |

The local Milestone 2 Nanoda replay reported zero typechecker errors and one pretty-printer error. The hosted replay reported zero errors.

## License

The original code and additions are licensed under [Apache-2.0](LICENSE). The upstream Apache-2.0 terms and notices are retained in `vendor/chudnovsky/SOURCE-NOTICE.txt`.
