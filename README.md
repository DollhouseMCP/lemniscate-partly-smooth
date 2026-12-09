# Restricted-denominator approximation to the lemniscate period

Let $\Omega=2\int_0^1(1-t^4)^{-1/2}\,dt$ and let $s_S(n)=\prod_{\ell\in S}\ell^{v_\ell(n)}$ be the part of a positive integer $n$ supported on a finite set of primes $S$. The restricted-denominator bounds use denominators as written. Milestone 6 uses a relative-height threshold for the LeVeque–Roth bound. Milestone 7 gives explicit thresholds for separated tuples.

## Theorems formalized in Lean 4

| Milestone | Scope | New endpoints | Total |
| --- | --- | ---: | ---: |
| 2 | For $q=c2^n$ with $1\le c\le q^\delta$, $0\le\delta<1$, and $\nu>1+\delta$, the error $\lvert\Omega-p/q\rvert$ exceeds $q^{-\nu}$. The pure-dyadic bound gives $\mu_2(\Omega)=1$ and $v_2(\Omega)=0$. | 4 | 4 |
| 3 | The partly smooth and pure-power bounds extend to every integer base $b\ge2$, with $0\le\delta\le1$ in the partly smooth bound. The finite-$S$ denominator bound is $\lvert\Omega-p/q\rvert>s_S(q)q^{-2-\varepsilon}$ for every $\varepsilon>0$ and all integers $p$. For $S$-smooth $q$ this gives exponent $1+\varepsilon$. The fixed-base exponents and, when $S$ contains a prime, the $S$-smooth exponents are $1$ and $0$. | 8 | 12 |
| 4 | For every finite $S$, $\varepsilon>0$, and $p\ne0$, the two-sided bound is $\lvert\Omega-p/q\rvert>s_S(\lvert p\rvert)s_S(q)q^{-2-\varepsilon}$. If both $\lvert p\rvert$ and $q$ are $S$-smooth, the error exceeds $q^{-\varepsilon}$. | 3 | 15 |
| 5A | Formalizes all paper corollaries, including digit runs, periodic words, Yu’s equal-block estimate, continued-fraction smooth-content decay, and mixed-radix runs. Extends denominator Ridout to rational affine images and two-sided and $S$-unit Ridout to nonzero rational multiples, including the half-period. | 19 | 34 |
| 5C | Extends two-sided and fixed-base bounds to $1/\Omega$. Bounds the next partial quotient jointly with both smooth factors of convergents. Proves divergence of fixed $S$-unit linear forms and shows that the supremum of approximation exponents for written $S$-unit ratios is zero when $S$ contains a prime. Excludes lower and upper mechanical tails for both numbers in every base. | 15 | 49 |
| 5B | Extends two-sided and $S$-unit Ridout to Gaussian rationals. Gives fixed Gaussian-base exponent $1$, simultaneous Lucas-pair non-approximation, and bounds for nonzero Gaussian-rational multiples. | 13 | 62 |
| 6 | Gives the LeVeque–Roth lower bound for $\Omega$ over $\mathbb Q(\sqrt{2})$ with exponent $2+\varepsilon$ in relative height, or $4+2\varepsilon$ in absolute Weil height. | 3 | 65 |
| 7 | Gives explicit Siegel–Landau separated-tuple impossibility theorems for partly smooth denominators, a dyadic benchmark, and reduced two-sided finite-$S$ approximation. | 3 | 68 |

The Milestone 4 endpoints are [`omega_twosided_ridout_reduced`](LemniscateDyadic/TwoSided.lean) for coprime pairs, `omega_twosided_ridout_nonzero` for all nonzero numerators including unreduced fractions, and `omega_S_unit_ridout` for the pure $S$-unit bound. The [axiom audit](Axioms.lean) lists all 68 public endpoints.

## Mathematical sources

The proof uses G. V. Chudnovsky’s elliptic interpolation minor from *The irrationality exponent of the lemniscate period* ([arXiv:2610.26539v1](https://arxiv.org/abs/2610.26539v1)). The [fetch script](scripts/fetch_chudnovsky.sh) installs the pinned snapshot at `vendor/chudnovsky` and verifies its `SOURCE-MANIFEST.json` and frozen files.

Yin-Kai Yu’s *Ridout's theorem for $\pi$* ([arXiv:2612.11441v1, §§2–4](https://arxiv.org/html/2612.11441v1#S2)) already uses two row decompositions of one cleared minor, numerator tags of the form `(Taylor order, additive degree)`, and a subsequence of normalized valuation profiles for $\pi$. Milestone 4 transfers these mechanisms to Chudnovsky’s actual elliptic interpolation minor for $\Omega$. It proves the elliptic cap on low-weight labels, the Bézout argument for combining prime-power divisibility and unscaling the minor, and the analytic collision bound for $U>1$, where $U$ is the total valuation weight.

The [paper](paper/dyadic-lemniscate.pdf) is by Mick Darling, Dollhouse Research. Lean verifies Corollary 4 for every base and its dyadic specialization and Section 8.2 uniformly in both block positions. The equal-block argument follows Yu, §5.2. [Corollary proofs](LemniscateDyadic/Corollaries.lean) · [Yu, §5.2](https://arxiv.org/html/2612.11441v1#S5.SS2)

The corollaries also cover $\log s_S(q_k)/\log q_k\to0$ and $v_\ell(q_k)/\log q_k\to0$ for Mathlib’s simple continued-fraction convergents and sublogarithmic zero and maximal-digit runs for unbounded mixed radices with a subpower cofactor. The affine proofs give the finite-$S$, pure smooth, and fixed-base bounds for $u\Omega+v$ and the two-sided and $S$-unit bounds for $u\Omega$ for any nonzero rational $u$. The half-period theorem spells out the integral without the factor of two. [Affine and rational-multiple proofs](LemniscateDyadic/Affine.lean)

For $1/\Omega$, the pure-base irrationality exponent is $1$, and equal blocks satisfy the same separation inequality as for $\Omega$. For the convergents of $\Omega$, the stronger consecutive-denominator bound is $q_{k+1}s_S(|p_k|)s_S(q_k)<q_k^{1+\varepsilon}$ eventually. The supremum of real $\nu$ for which $|\Omega-u/v|<v^{-\nu}$ holds for positive $S$-units $u,v$ with arbitrarily large written denominators $v$ is zero when $S$ contains a prime. See `omega_S_unit_approximation_exponent_zero`. The Sturmian obstruction applies at every tail offset, for both rounding conventions and every irrational slope in $(0,1)$. [Reciprocal](LemniscateDyadic/Reciprocal.lean) · [Convergents](LemniscateDyadic/ConvergentDecay.lean) · [S-units](LemniscateDyadic/SUnits.lean) · [Sturmian words](LemniscateDyadic/Sturmian.lean)

## Gaussian-rational Ridout for split primes

For $p,q\in\mathbb Z[i]$, all heights and smooth parts use the complex modulus $\lvert z\rvert=\|z\|_{\mathbb C}=\sqrt{N(z)}$, where the algebraic norm is $N(z)=\lvert z\rvert^2$. A finite set $S$ satisfies `GaussianPrimeSet` when its members are pairwise non-associated Gaussian primes. For $z\ne0$, put $s_S(z)=\prod_{\pi\in S}\pi^{v_\pi(z)}$, so $|s_S(z)|=\prod_{\pi\in S}|\pi|^{v_\pi(z)}$. The predicate `GaussianSupported S z` says that each Gaussian prime divisor of $z$ is associated to a member of $S$.

For $\varepsilon>0$ and all sufficiently large written $|q|$, the two-sided bound is $|\Omega-p/q|>|s_S(p)|\,|s_S(q)|\,|q|^{-2-\varepsilon}$. If both $p$ and $q$ are $S$-supported, the error exceeds $|q|^{-\varepsilon}$. Nonempty $S$ gives infinite families of $S$-units, while the empty set supports only Gaussian units among nonzero elements. The two-sided and $S$-unit endpoints require $p\ne0$. [Gaussian Ridout proofs](LemniscateDyadic/GaussianRidout.lean)

For $\beta\in\mathbb Z[i]$ with $|\beta|>1$, the partly smooth bound applies to $q=c\beta^n$ with $|c|\le |q|^\delta$, $0\le\delta\le1$, and $\nu>1+\delta$. For pure powers the error exceeds $|\beta|^{-(1+\varepsilon)n}$ eventually and $\mu_\beta^{\mathbb Z[i]}(\Omega)=1$ with respect to the scale $|\beta|^{-n\nu}$. The partly smooth and pure-power base bounds, including the $2+i$ specialization and the multiple pure-base bound, allow all $p\in\mathbb Z[i]$, including zero. [Gaussian base proofs](LemniscateDyadic/GaussianBase.lean)

The cases $S=\varnothing$, inert rational primes, $1+i$, and conjugate-closed pairs $\{\pi,\bar\pi\}$ parallel real Ridout or have comparable or weaker estimates from rational smooth parts. Selecting $S=\{2+i\}$ excludes the conjugate $2-i$. With $|2+i|=\sqrt5$, the Gaussian error exceeds $5^{-(1+\varepsilon)n/2}=|(2+i)^n|^{-1-\varepsilon}$. Rationalizing to $5^n$ and using real Ridout on the real part gives only the scale $5^{-(1+\varepsilon)n}=|(2+i)^n|^{-2-2\varepsilon}$.

Writing $\beta^n=u_n+iv_n$, the Lucas-pair endpoints bound the simultaneous maximum $\max(|\Omega u_n-a|,|\Omega v_n-b|)>|\beta|^{-\varepsilon n}$ for all integers $a,b$ and all sufficiently large $n$. For $\beta=2+i$ the lower bound is $5^{-\varepsilon n/2}$. The four multiple endpoints cover $(r/s)\Omega$ for $r/s\in\mathbb Q(i)^\times$, including $i\Omega$ and $(1+i)\Omega/2$. The additive shift is fixed at zero. [Gaussian corollaries](LemniscateDyadic/GaussianCorollaries.lean)

The `splitPrimeCleared` smoke check uses a toy $3\times3$ cleared minor separate from the elliptic minor selection. Its determinant is $3(2+i)$, divisible by $2+i$ and indivisible by $2-i$. The associate-class control excludes $\{2+i,1-2i\}$ from a single prime set. Section 12 of the paper lists the 13 Gaussian endpoints. [Controls](Controls.lean) · [Paper](paper/dyadic-lemniscate.pdf)

## Sharp LeVeque–Roth approximation over $\mathbb Q(\sqrt{2})$

Section 13 sets $K_0=\mathbb Q(\sqrt{2})$ with embeddings $\iota_1(a+b\sqrt{2})=a+b\sqrt{2}$ and $\iota_2(a+b\sqrt{2})=a-b\sqrt{2}$. For coprime $x,y\in\mathbb Z[\sqrt{2}]$ with $y\ne0$, the relative height is

$$
H_{K_0}(x/y)=\max(|\iota_1(x)|,|\iota_1(y)|)\,\max(|\iota_2(x)|,|\iota_2(y)|).
$$

For arbitrary pairs, `relativeHeight x y` divides this coordinate product by $|N_{K_0/\mathbb Q}(\gcd_{\mathbb Z[\sqrt{2}]}(x,y))|$. The resulting height is $H_{K_0}(\alpha)=H(\alpha)^2$, the square of the absolute Weil height. For coprime pairs it equals the Mahler measure of the primitive relative characteristic polynomial $N(y)X^2-\operatorname{Tr}(x\bar y)X+N(x)\in\mathbb Z[X]$. On reduced rationals $a/q$ with $q>0$, $H_{K_0}(a/q)=\max(|a|,q)^2$. [`relativeHeight_eq_primitive_mahlerMeasure`](LemniscateDyadic/QuadraticMahler.lean)

For each $\varepsilon>0$ there is a real cutoff $H_0$ above which $|\Omega-\alpha|>H_{K_0}(\alpha)^{-(2+\varepsilon)}=H(\alpha)^{-(4+2\varepsilon)}$. Rational inputs are included as elements of $K_0$. The three Lean endpoints formalize lower bounds only.

- `omega_quadratic_coordinate_height` uses the raw coordinate product. It gives the relative-height bound on reduced pairs.
- `omega_quadratic_leveque_roth` uses the relative height for $x/y$.
- `omega_quadratic_leveque_roth_triple` uses the same relative height for $(a+b\sqrt{2})/q$ with $a,b\in\mathbb Z$ and positive integer $q$.

The relative-height and triple endpoints require no input coprimality. `EuclideanDomain.gcd` cancels common ideal factors in $\mathbb Z[\sqrt{2}]$. For $1/(3-\sqrt{2})=(3+\sqrt{2})/7$, the factor $3+\sqrt{2}$ divides $7$ and has norm $7$. The two raw heights are $7$ and $49$, and the relative height is $7$ in both presentations. The endpoints allow zero numerators. The real cutoff has no separate $2\le H_0$ clause. [Quadratic lower bounds](LemniscateDyadic/Quadratic.lean)

The proof clears one selected minor directly in $\mathbb Z[i,\sqrt{2}]$ (`GaussianSqrtTwo`). Its nonzero determinant satisfies $z\sigma(z)\in\mathbb Z[i]\setminus\{0\}$, giving $1\le|\iota_1(z)|\,|\iota_2(z)|$ under the extensions fixing $i$. The conjugate minor is bounded at the unshifted `basePoint + 0` (`unshifted_log_det_le`). The inequality $|y_i|\,|\sigma(y_i)|\max(1,|\sigma(x_i/y_i)|)\le\operatorname{coordinateHeight}(x_i,y_i)$ (`selected_log_det_lower`) absorbs the conjugate growth into relative height after gcd reduction, with zero extra factor-of-two loss.

**[PROSE-ONLY] Sharpness.** Section 13 gives the elementary pigeonhole argument for infinitely many $p/q\in K_0\setminus\mathbb Q$ with $|\Omega-p/q|\ll H_{K_0}(p/q)^{-2}$. Schneider’s 1941 beta-value theorem applied to $\Omega=\tfrac12 B(1/4,1/2)$ gives $\Omega\notin K_0$, so the pigeonholed values $p-\Omega q$ are distinct. Chudnovsky’s rational exponent $\mu(\Omega)=2$ excludes an infinite rational subsequence. Lean’s `omega_irrational` only excludes $\mathbb Q$. Neither the beta-value theorem nor the ordinary exponent is a hypothesis of the three lower bounds. [Section 13](paper/dyadic-lemniscate.pdf#nameddest=section.13) · [Schneider (1941)](https://doi.org/10.1515/crll.1941.183.110)

## Explicit Siegel–Landau separated-tuple bounds

All three Milestone 7 results are Siegel–Landau-type separated $m$-tuple impossibility theorems. Each asserts that no ordered tuple of $m_0$ distinct rational values $p_i/q_i$, with $p_i\in\mathbb Z$ and $q_i\in\mathbb N$, meets its error inequality at every entry and satisfies the explicit thresholds $(m_0,D_0,W_0)$ or $(m_0,D_0,Q_0)$. Write $w_i=\lceil\log q_i\rceil$ with natural logarithms. In all three results the ordered separation requirement is $w_i>\max(1,D_0\prod_{j<i}w_j)$ at every index, with empty product $1$. The largest single exception still has an ineffective height cutoff $Q_0(\varepsilon)$ by the Roth–Ridout–Chudnovsky method. The auxiliary interpolation parameter $H$ remains cofinal and existential inside the proof (`cofinal_minors_at_thresholds`). All external tuple thresholds are explicit closed-form computable functions of the rational inputs and, where applicable, the finite set $S$. [Paper §14](paper/dyadic-lemniscate.pdf#nameddest=section.14)

- [`omega_siegel_landau_partly_base_explicit`](LemniscateDyadic/SiegelLandau.lean) takes integer $b\ge2$ and rationals $\delta,\nu$ with $0\le\delta<1$ and $1+\delta<\nu$. It uses $\varepsilon=\nu-1-\delta$ and requires $q_i\ge2$, $\log q_i\ge W_0(\varepsilon)$, $q_i=c_i b^{n_i}$ with $c_i,n_i\in\mathbb N$ and $1\le c_i\le q_i^\delta$, and $\lvert\Omega-p_i/q_i\rvert\le q_i^{-\nu}$. The thresholds use the following formulas, with $\lceil x\rceil_+$ the ceiling in $\mathbb N$.

  $$
  \begin{aligned}
  \operatorname{step}(\varepsilon)&=\min(\varepsilon,1)/128,\\
  \operatorname{dimensionHalf}(\varepsilon)&=\lceil100000/\operatorname{step}(\varepsilon)^8\rceil_++1,\\
  m_0(\varepsilon)=\operatorname{tupleLength}(\varepsilon)&=2\operatorname{dimensionHalf}(\varepsilon),\\
  W_0(\varepsilon)=\operatorname{minWeight}(\varepsilon)&=\left\lceil
  \frac{8\operatorname{tupleLength}(\varepsilon)+16}{\operatorname{step}(\varepsilon)^2}
  \right\rceil_++1,\\
  D_0(\varepsilon)&=2^{(2\operatorname{tupleLength}(\varepsilon)+20)(8\operatorname{tupleLength}(\varepsilon)+40)}.
  \end{aligned}
  $$

- [`omega_siegel_landau_dyadic_benchmark`](LemniscateDyadic/SiegelLandau.lean) specializes to $b=2$, $\delta=0$, $\nu=2$, and $\varepsilon=1$. For $q_i=2^{n_i}$ with $n_i\in\mathbb N$, it requires $2^{3777893186295716170957848578}\le2^{n_i}$ and $\lvert\Omega-p_i/2^{n_i}\rvert\le(2^{n_i})^{-2}$. The exact constants are $m_0=14411518807585587200002$, $W_0=1888946593147858085478924289$, $Q_0=2^{3777893186295716170957848578}$, and $D_0=2^{3323069989462289682263898752418367458508801344}$. Here $Q_0=2^{2W_0}$ ensures $\log q_i\ge W_0$, and Lean writes the separation power using $\operatorname{separationPower}(n)=2^n$.

- [`omega_siegel_landau_twosided_finite_S_explicit`](LemniscateDyadic/SiegelLandauProfiles.lean) takes finite $S\subset\mathbb N$ and $\varepsilon\in\mathbb Q_{>0}$. It uses $m_0=\operatorname{profileTupleLength}(S,\varepsilon)$, $W_0=\operatorname{profileMinWeight}(\varepsilon)$, and the separation factor $D_0(\operatorname{profileStep}(\varepsilon))$ from the partly smooth theorem. It requires $q_i\ge2$, $\log q_i\ge W_0$, and nonzero reduced fractions ($p_i\ne0$ and $\gcd(\lvert p_i\rvert,q_i)=1$), with $\lvert\Omega-p_i/q_i\rvert\le s_S(\lvert p_i\rvert)s_S(q_i)q_i^{-(2+\varepsilon)}$. The factors $s_S$ use $v_r(a)=0$ for nonprime $r\in S$.

  $$
  \begin{aligned}
  \operatorname{profileStep}(\varepsilon)&=\min(\varepsilon,1)/2,\\
  \operatorname{binResolution}(S,\varepsilon)&=\left\lceil\frac{8(|S|+1)}{\min(\varepsilon,1)}\right\rceil_++1,\\
  \operatorname{binCount}(S,\varepsilon)&=(2\operatorname{binResolution}(S,\varepsilon)+1)^{2|S|},\\
  \operatorname{profileTupleLength}(S,\varepsilon)&=\operatorname{binCount}(S,\varepsilon)
    \operatorname{tupleLength}(\operatorname{profileStep}(\varepsilon)),\\
  \operatorname{profileMinWeight}(\varepsilon)&=\operatorname{minWeight}(\operatorname{profileStep}(\varepsilon))
    +\lceil6/\min(\varepsilon,1)\rceil_++4.
  \end{aligned}
  $$

  For $S=\emptyset$, $\operatorname{binCount}(\emptyset,\varepsilon)=1$ and the smooth factors are $1$, giving an explicit separated-tuple Roth bound at exponent $2+\varepsilon$.

**[PROSE-ONLY] Remark (Dyadic-band corollary / counting interpretation).** Sampling one distinct exception per band above $Q_0$ can occupy at most $m_0-1$ successive bands when the selected weights meet the prefix-product separation. This prevents arbitrarily long super-exponentially separated towers of exceptions. The benchmark constants $m_0\approx1.44\times10^{22}$ and $D_0\approx2^{3.32\times10^{45}}$ are unoptimized proof-friendly explicit bounds with no claim of sharpness.

**Formalized.** All three rational endpoints, the explicit dimension, separation, log-weight and profile formulas, and the analytic majorants $2\le\Omega\le4$, `growthBase` $=10^{24}$, `fixedWeightCost` $\le256$, and quadratic cost $\le1000$.

**Not formalized in PR #8.** Effective single-exception height cutoffs $Q_0(\varepsilon)$, real-valued $\delta,\nu,\varepsilon$ inputs to the explicit formulas, unreduced two-sided finite-$S$ tuples, explicit Siegel–Landau bounds over $\mathbb Q(\mathrm i)$ or $\mathbb Q(\sqrt{2})$, and optimized or minimal constants.

Build the [TeX source](paper/dyadic-lemniscate.tex) with `tectonic paper/dyadic-lemniscate.tex`.

## Verification

The formalization and review used Dollhouse multi-agent orchestration across multiple AI providers (OpenAI Codex, Anthropic Claude, and Google Antigravity). The review used Dollhouse expert ensembles, including the adversarial Paper-to-Lean alignment ensemble `lean4-paper-alignment-redteam` alongside `diophantine-transcendence-referee`, `diophantine-restricted-base-audit`, `lean4-formalization-auditor`, `lean4-statement-and-axiom-audit`, and `research-claims-fact-checker`.

Mathematical verification of the formal theorems rests on the Lean 4 kernel and pinned, unmodified upstream dependencies. The Milestone 5C audit covered 64 declarations, including all 49 public endpoints, with exactly the standard axioms `[propext, Classical.choice, Quot.sound]` and zero `sorry`. Verification matched all 989 of 989 frozen Chudnovsky files to the pinned manifest. `lean4export` exported the endpoints and their dependencies for external kernel replay with Nanoda.

Hosted GitHub Actions Linux Run #48369844979 verified the exact axiom set `[propext, Classical.choice, Quot.sound]` for 90 audited declarations in `Axioms.lean`, including all 68 public endpoints. Milestone 7 made zero edits to `vendor/chudnovsky/` and the hosted job matched all 989 of 989 frozen files. Hosted Nanoda checked 124,945 declarations with zero errors and exited with code 0. [Hosted run](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48369844979) · [Hosted receipt](validation/milestone7-siegel-landau-lean4.txt)

The integrated Milestone 6 hosted run checked exactly the same axiom set for 87 audited declarations, including all 65 public endpoints. All 989 frozen Chudnovsky files matched. Hosted Nanoda checked 124,551 declarations with zero errors and exited with code 0. [Hosted run](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48313571024)

The combined M5B/M5C hosted build audits 77 declarations with exactly the standard axioms, and the hosted Nanoda replay verifies all 62 public endpoints. Nanoda checked 124,280 declarations with zero errors and exited with code 0.

### Milestone 5A local verification

Pinned Nanoda checked 123,842 declarations with zero errors. The local export SHA-256 is `0e953da9e57f86ffe5adcf4b9cd09b2966858e29f92ffbdb02f409f08c31af9e`. [Local replay receipt](validation/milestone5a-lean4.txt)

### Milestone 5B local verification (47 endpoints, pre-M5C merge)

The local build completed 5,855 Lake jobs and audited 62 declarations. Pinned Nanoda checked 124,218 declarations with zero errors and exited with code 0. [Local replay receipt](validation/milestone5b-gaussian-lean4.txt)

### Milestone 5C local verification

The [local replay receipt](validation/milestone5c-gem2-gem3-lean4.txt) records 5,846 Lake jobs and 64 audited declarations, including all 49 public endpoints. Pinned Nanoda checked 123,906 declarations with zero errors and exited with code 0.

## Hosted GitHub Actions

| Milestone | Proof head | Hosted checkout | Run | Lean jobs | Audited / endpoints | Nanoda declarations / errors | Export SHA-256 |
| --- | --- | --- | --- | ---: | ---: | ---: | --- |
| 2 | [`7bd136a2`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/7bd136a2e5a53a62c26ddc6735601daaed0b83b3) | [`7bd136a2`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/7bd136a2e5a53a62c26ddc6735601daaed0b83b3) | [#48154128787](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48154128787) | 5,820 | 19 / 4 | 123,217 / 0 | `5dfb5d7e604199335de566f91ab59d5b82256875b13e068fc170e3a300275e80` |
| 3 | [`58c0354c`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/58c0354c99a65a8ef858ec884b2c4020fafb6773) | [`8a34ead`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/8a34eade04bd6a3c0e01735ec64745788d3bc4f6) | [#48196098578](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48196098578) | 5,822 | 27 / 12 | 123,290 / 0 | `a31dca316dc7373b0516cb541ebe3b7997ee291009f5f4b4c1442d726ecf20f7` |
| 4 | [`958bccf3`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/958bccf335674f095e4c6372db1e34c8d8e0f619) | [`809ede4`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/809ede4809c7d77695530748dfc47ddaf1788190) | [#48207503846](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48207503846) | 5,826 | 30 / 15 | 123,485 / 0 | `d4ef4fc9060c66de6e15e7871e2b8877e3280525660101df89f9d52439cb944d` |
| 5A | `58f1e4c5` | `7c5004d` | [#48271572907](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48271572907) ([job 148190482671](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48271572907/job/148190482671)) | 5,842 | 49 / 34 | 123,842 / 0 | `5a18214ac522cb41c3859e1fd4ce5bcf35896bf5954fb1e7ca41c43ec4e7fac2` |
| 5B (47 endpoints, pre-M5C merge) | `7e179ba4` | `de1c0e0` | [#48294814909](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48294814909) ([job 148271319853](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48294814909/job/148271319853)) | 5,855 | 62 / 47 | 124,218 / 0 | `d6be5a4c6276d3fff85590a11a352cb7965b9d548f9e6eaf618262e93209004b` |
| 5C | `65124f73` | `36788bb` | [#48289997606](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48289997606) ([job 148254643078](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48289997606/job/148254643078)) | 5,846 | 64 / 49 | 123,906 / 0 | `a19d077435162937bfab40fd3ef38d7f7cf9218925d30b2c68b6748ac82e5f84` |
| 5B + 5C (combined) | `089abf24` | `34e51b9` | [#48302111251](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48302111251) ([job 148296861912](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48302111251/job/148296861912)) | 5,859 | 77 / 62 | 124,280 / 0 | `cf22fa73c5ec837c2bd4aa35e40a0a686fd291f092566fb20755654a55b62ec7` |
| 6 (integrated, 65 endpoints) | `f5382c1a` | `40a3d66` | [#48313571024](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48313571024) ([job 148336858226](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48313571024/job/148336858226)) | 5,906 | 87 / 65 | 124,551 / 0 | `e208a16987035d392bc1d6cfd1fa0d11304572b264bd4d7baa8dd0fe5f1b8cc9` |
| 7 | `292bf715` | `16acd261` | [#48369844979](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48369844979) ([job 148538758621](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48369844979/job/148538758621)) | 5,916 | 90 / 68 | 124,945 / 0 | `99e384863a2d4f8f5c7e79155079ec12b779eb7cccbc6440e5f737f4580279c5` |

The Milestone 3 and 4 hosted checkouts were GitHub test merges. Each had zero file diff against its listed proof head. Milestone 5A ran on GitHub test merge `7c5004d` for PR head `881947a8`, whose proof and replay configuration matches `58f1e4c5`. Milestone 5C ran on test merge `36788bb`, merging PR head `7d68ce9e` into `62f19f9d`. The hosted job verified the exact standard axiom set for all 64 audited declarations and matched all 989 frozen Chudnovsky files. Nanoda exited with code 0. Milestone 5B ran for 32m9s on test merge `de1c0e0`, merging `7e179ba4` into `ca796f5c`. All 62 audited declarations had the exact standard axiom set, all 989 frozen files matched, and Nanoda exited with code 0. [Hosted receipt](validation/milestone5b-gaussian-lean4.txt)

Milestone 6 completed successfully in 31m5s on test merge `40a3d66`, merging `f5382c1a` into `162ac3d1`. [Hosted receipt](validation/milestone6-quadratic-lean4.txt)

Milestone 7 checked out test merge `16acd261`, merging `292bf715` into `7a265980`. The test merge has the same file tree as the proof head. [Hosted receipt](validation/milestone7-siegel-landau-lean4.txt)

### Local replay

| Milestone | Local export SHA-256 | Validation record |
| --- | --- | --- |
| 2 | `5dfb5d7e604199335de566f91ab59d5b82256875b13e068fc170e3a300275e80` | [Local receipt](validation/dyadic-lean4.txt) |
| 3 | `0a6a610b0f180709e958d1e4e962687049add92c075c93e0ee2c79f6ecf821b4` | [Local receipt](validation/milestone3-lean4.txt) |
| 4 | `09f28d279f197939e808b6dd862113b00e41731f0de12c4f1d55913e1567c907` | [Local receipt](validation/milestone4-lean4.txt) |
| 5A | `0e953da9e57f86ffe5adcf4b9cd09b2966858e29f92ffbdb02f409f08c31af9e` | [Local receipt](validation/milestone5a-lean4.txt) |
| 5B (47 endpoints, pre-M5C merge) | `5d22a3ef6140b31296ecec537aeaca172c9978bbbe8a3a0d6f6f7fe1b7f2b7fe` | [Local receipt](validation/milestone5b-gaussian-lean4.txt) |
| 5C | `6bbf496d0d186f0cf584e97e284cc6ae9111be8e060c86eeaee087361acc5429` | [Local receipt](validation/milestone5c-gem2-gem3-lean4.txt) |
| 6 (52 endpoints, pre-PR #5 integration) | `2a4a396560d784a333ee9634c0cb3a9ec97e55739688ea6e25680cd3df6ff0e7` | [Local receipt](validation/milestone6-quadratic-lean4.txt) |

The Milestone 6 local replay at `01a27266` completed 5,893 Lake jobs and audited 74 declarations, including all 52 public endpoints. Local Nanoda checked 124,334 declarations with zero errors and exited with code 0.

The local Milestone 2 Nanoda replay reported zero typechecker errors and one pretty-printer error. The hosted replay reported zero errors.

## License

The original code and additions are licensed under [Apache-2.0](LICENSE). The upstream Apache-2.0 terms and notices are retained in `vendor/chudnovsky/SOURCE-NOTICE.txt`.
