# Restricted-denominator approximation to the lemniscate period

Let $\Omega=2\int_0^1(1-t^4)^{-1/2}\,dt$ and let $s_S(n)=\prod_{\ell\in S}\ell^{v_\ell(n)}$ be the part of a positive integer $n$ supported on a finite set of primes $S$. All the lower bounds below hold above a denominator threshold that may depend on the chosen parameters. Denominators are counted as written.

## Theorems formalized in Lean 4

| Milestone | Scope | New endpoints | Total |
| --- | --- | ---: | ---: |
| 2 | For $q=c2^n$ with $1\le c\le q^\delta$, $0\le\delta<1$, and $\nu>1+\delta$, the error $\lvert\Omega-p/q\rvert$ exceeds $q^{-\nu}$. The pure-dyadic bound gives $\mu_2(\Omega)=1$ and $v_2(\Omega)=0$. | 4 | 4 |
| 3 | The partly smooth and pure-power bounds extend to every integer base $b\ge2$, with $0\le\delta\le1$ in the partly smooth bound. The finite-$S$ denominator bound is $\lvert\Omega-p/q\rvert>s_S(q)q^{-2-\varepsilon}$ for every $\varepsilon>0$ and all integers $p$. For $S$-smooth $q$ this gives exponent $1+\varepsilon$. The fixed-base exponents and, when $S$ contains a prime, the $S$-smooth exponents are $1$ and $0$. | 8 | 12 |
| 4 | For every finite $S$, $\varepsilon>0$, and $p\ne0$, the two-sided bound is $\lvert\Omega-p/q\rvert>s_S(\lvert p\rvert)s_S(q)q^{-2-\varepsilon}$. If both $\lvert p\rvert$ and $q$ are $S$-smooth, the error exceeds $q^{-\varepsilon}$. | 3 | 15 |

The Milestone 4 endpoints are [`omega_twosided_ridout_reduced`](LemniscateDyadic/TwoSided.lean) for coprime pairs, `omega_twosided_ridout_nonzero` for all nonzero numerators including unreduced fractions, and `omega_S_unit_ridout` for the pure $S$-unit bound. The Lean sources and [axiom audit](Axioms.lean) cover all 15 public endpoints.

## Mathematical sources

The proof uses G. V. Chudnovsky’s elliptic interpolation minor from *The irrationality exponent of the lemniscate period* ([arXiv:2610.26539v1](https://arxiv.org/abs/2610.26539v1)). The [fetch script](scripts/fetch_chudnovsky.sh) installs the pinned snapshot at `vendor/chudnovsky` and verifies its `SOURCE-MANIFEST.json` and frozen files.

Yin-Kai Yu’s *Ridout's theorem for $\pi$* ([arXiv:2612.11441v1, §§2–4](https://arxiv.org/html/2612.11441v1#S2)) already uses two row decompositions of one cleared minor, numerator tags of the form `(Taylor order, additive degree)`, and a subsequence of normalized valuation profiles for $\pi$. Milestone 4 transfers these mechanisms to Chudnovsky’s actual elliptic interpolation minor for $\Omega$. It proves the elliptic cap on low-weight labels, the Bézout argument for combining prime-power divisibility and unscaling the minor, and the analytic collision bound for $U>1$, where $U$ is the total valuation weight.

The [paper](paper/dyadic-lemniscate.pdf) is by Mick Darling, Dollhouse Research. It includes the dyadic proof and the Milestone 3 and 4 theorem statements and proof summaries. The bounds on binary digit runs and periodic word matches (Corollary 4) and the equal-block separation estimate (Section 8.2) are prose deductions outside the 15 Lean-verified endpoints. The equal-block argument follows [Yu, §5.2](https://arxiv.org/html/2612.11441v1#S5.SS2).

Build the [TeX source](paper/dyadic-lemniscate.tex) with `tectonic paper/dyadic-lemniscate.tex`.

## Verification

The formalization and review used Dollhouse multi-agent orchestration across multiple AI providers (OpenAI Codex, Anthropic Claude, and Google Antigravity). The review used Dollhouse expert ensembles, including the adversarial Paper-to-Lean alignment ensemble `lean4-paper-alignment-redteam` alongside `diophantine-transcendence-referee`, `diophantine-restricted-base-audit`, `lean4-formalization-auditor`, `lean4-statement-and-axiom-audit`, and `research-claims-fact-checker`.

Mathematical verification of the formal theorems rests on the Lean 4 kernel and pinned, unmodified upstream dependencies. The final audit covered 30 declarations, including all 15 public endpoints, with exactly the standard axioms `[propext, Classical.choice, Quot.sound]` and zero `sorry`. Verification matched all 989 of 989 frozen Chudnovsky files to the pinned manifest. `lean4export` exported the endpoints and their dependencies for external kernel replay with Nanoda.

### Hosted GitHub Actions

| Milestone | Proof head | Hosted checkout | Run | Lean jobs | Audited / endpoints | Nanoda declarations / errors | Export SHA-256 |
| --- | --- | --- | --- | ---: | ---: | ---: | --- |
| 2 | [`7bd136a2`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/7bd136a2e5a53a62c26ddc6735601daaed0b83b3) | [`7bd136a2`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/7bd136a2e5a53a62c26ddc6735601daaed0b83b3) | [#48154128787](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48154128787) | 5,820 | 19 / 4 | 123,217 / 0 | `5dfb5d7e604199335de566f91ab59d5b82256875b13e068fc170e3a300275e80` |
| 3 | [`58c0354c`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/58c0354c99a65a8ef858ec884b2c4020fafb6773) | [`8a34ead`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/8a34eade04bd6a3c0e01735ec64745788d3bc4f6) | [#48196098578](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48196098578) | 5,822 | 27 / 12 | 123,290 / 0 | `a31dca316dc7373b0516cb541ebe3b7997ee291009f5f4b4c1442d726ecf20f7` |
| 4 | [`958bccf3`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/958bccf335674f095e4c6372db1e34c8d8e0f619) | [`809ede4`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/commit/809ede4809c7d77695530748dfc47ddaf1788190) | [#48207503846](https://github.com/DollhouseMCP/lemniscate-partly-smooth/actions/runs/48207503846) | 5,826 | 30 / 15 | 123,485 / 0 | `d4ef4fc9060c66de6e15e7871e2b8877e3280525660101df89f9d52439cb944d` |

The Milestone 3 and 4 hosted checkouts were GitHub test merges. Each had zero file diff against its listed proof head.

### Local replay

| Milestone | Local export SHA-256 | Validation record |
| --- | --- | --- |
| 2 | `5dfb5d7e604199335de566f91ab59d5b82256875b13e068fc170e3a300275e80` | [Local receipt](validation/dyadic-lean4.txt) |
| 3 | `0a6a610b0f180709e958d1e4e962687049add92c075c93e0ee2c79f6ecf821b4` | [Local receipt](validation/milestone3-lean4.txt) |
| 4 | `09f28d279f197939e808b6dd862113b00e41731f0de12c4f1d55913e1567c907` | [Local receipt](validation/milestone4-lean4.txt) |

The local Milestone 2 Nanoda replay reported zero typechecker errors and one pretty-printer error. The hosted replay reported zero errors.

## License

The original code and additions are licensed under [Apache-2.0](LICENSE). The upstream Apache-2.0 terms and notices are retained in `vendor/chudnovsky/SOURCE-NOTICE.txt`.
