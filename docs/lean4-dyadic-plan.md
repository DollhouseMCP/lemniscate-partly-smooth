# Lean 4 blueprint for the dyadic lemniscate period

**Status.** Phase 1 is a manuscript and exact arithmetic controls. The dyadic theorems have yet to be formalized. The verification recorded in the source release is for Chudnovsky's ordinary irrationality-exponent theorem.

## Dependency and source verification

The companion project is the `anc/lean/` subtree of the public [arXiv:2610.26539v1 source archive](https://arxiv.org/src/2610.26539v1). Appendix A of the [pinned PDF](https://arxiv.org/pdf/2610.26539v1) identifies the release as `lemniscate-v1-2026-10-16`. No separate public Git repository for the companion's `QuadraticPi/` files was located. The [OpenAI Math revision](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb) identifies the provenance of the selected `OAI/` modules. The frozen archive supplies the exact files to import.

| Component | Pin |
| --- | --- |
| Source archive SHA-256 | `afdeb9e8aafa4476fac151a1efd1fd2472aa87b16ee33b837bc5462b369d1fce` |
| PDF SHA-256 | `fb7641172cc35c22b02206fb537e018fbc42e1805bc30cb8477a41fd62f4460f` |
| Lean | `leanprover/lean4:v4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| OAI provenance | `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb` |
| Lake project and full target | `quadraticPiPilot`, `QuadraticPi.LemniscateEPA6Complete` |

The versioned PDF and source were retrieved. The bundled `scripts/verify_snapshot.py` passed on all 989 manifested files. The PDF was checked for (2.1), (3.1)–(3.5), (4.1)–(4.11), (5.21)–(5.35), and (6.1)–(6.11). The declaration links [L097] and [L142] were resolved against the actual source. The original Lean build logs and per-declaration audit are bundled under `validation/`. Phase 1 checked the archive and source declarations.

For implementation, fetch and hash-check the archive, extract it into a local dependency directory, and keep its `lake-manifest.json`, `lean-toolchain`, and source notices. Build the frozen baseline with the following commands from `anc/lean/`.

```sh
python3 scripts/verify_snapshot.py
lake exe cache get
lake build QuadraticPi.LemniscateEPA6Complete
lake env lean validation/LemniscatePublicationAudit.lean
```

On Linux or WSL the supplied `scripts/bounded_lake.py` can run the Lake commands with the release's concurrency bounds. Use the extracted project as a Lake path dependency, import the required modules, and put the dyadic statements and proofs in their own namespace. The release identifies the upstream OAI portions as Apache-2.0 and leaves the author's original additions without a new code-license election. The reproducible dependency plan uses the public archive and a local checkout. Phase 1 carries only its pins and provenance.

## Exact sites for the exponent change

Line numbers refer to the frozen `anc/lean/` tree.

| Site | Implementation |
| --- | --- |
| `QuadraticPi/LemniscateLocal.lean:115`, `ellipticLog_trunc_lcm_cleared` [L097] | Reuse the truncation-clearing lemma with $N=U_i+1$. Retain the integral $x_*$ and velocity series and the coefficient identity behind the clearing. |
| `QuadraticPi/LemniscateDisplacementBounds.lean:60,101,121` | `norm_rowScalar_exp_weighted`, `gridDelta_exp_bound`, and `gridDelta_cost_nonneg` already use `0 ≤ nu`. The basic bound at line 39 accepts any real exponent given the coordinate bounds. |
| `QuadraticPi/LemniscateTranslatedDeterminant.lean:194–219` | `displaced_determinant_log_bound` [L134] already has `0 ≤ nu` at line 200. Use the actual approximation exponent in both the displacement estimate and the maximum. |
| `QuadraticPi/LemniscateSameMinorBound.lean:41–59` | Generalize `explicit_bound_of_norm_transfer` [L137] to `(hnu : 0 ≤ nu)`. Remove the derived `hnu0` at line 59 and pass `hnu` at lines 70 and 82. Carry the separate data index through `clearedMinor` at lines 28–37. |
| `QuadraticPi/LemniscateExponentConditional.lean:92–105` | The definition `QuadraticPi.LemniscateExponentConditional.SameMinorAnalyticStatement` imposes `2 < nu` at line 93. Provide a generalized interface with `0 ≤ nu` and an independent scalar-data index. |
| `QuadraticPi/LemniscateAnalyticRemainder.lean:74–96` | Generalize the finite-to-eventual wrapper `sameMinorAnalyticStatement_of_explicit_bound`. Its finite input has `2 < nu` at line 76. The limit calculation uses fixed data. |
| `QuadraticPi/LemniscateIrrationalityExponent.lean:40–45` | [L142] is the **proof** of the interface, `QuadraticPi.LemniscateIrrationalityExponent.sameMinorAnalyticStatement`. Follow its use of `norm_actual_minor_le` with the generalized estimate. Preserve the unaltered upstream theorems as baseline controls. |
| `QuadraticPi/LemniscateDataConstruction.lean:26–38,92–95,99–128,129ff.` | `ScalarData nu cost` contains `P : Parameters nu`, whose gap is positive by construction (`OAI/NumberTheory/PiExponent/Approximation/Parameters.lean:99ff.`). Thus changing the wrapper premise alone gives no usable small-exponent instance. Index `ScalarData` by `nuEff = nu + (1 - delta)`. Expose the actual `nu` as a separate argument to the analytic cost in the dyadic adapter. In the successive denominator choice use positivity of the actual exponent to force `p i ≠ 0`. Reuse the threshold construction and separately prove the strengthened dimension and weight budgets. |

At the type level, keep `d : ScalarData nuEff fixedCost` and its existing geometry, packet, column, and remainder data. The dyadic analytic cost can be expressed as `analyticError d fixedWeightCost wmin + (nu - nuEff) / wmin`, or directly as the same unfolded formula with `nu` in the last numerator. Prove the finite analytic estimate for all `0 ≤ nu`, then package the eventual version with the same `Tendsto` witness. Specialize both only after the actual and effective exponents have been related. The finite proof can call the published displacement and translated-determinant lemmas as they stand.

## Proof implementation

1. **Freeze the literal endpoints.** Put the intended statements in an isolated `Spec.lean` that imports Mathlib alone. Use the exact integral, natural denominators and real powers, including the non-strict bound on the cofactor. Use `∀ N, ∃ n ≥ N` for infinitely many written indices.
2. **Transport the integral.** Reuse `LemniscateTarget.lean:27` and the geometry and normalization behind [L005]–[L007], [L061]–[L066]. Reuse `LemniscateGrid.lean`, the cofinal selected minors [L096], and the norm transport in the source module of [L142]. Establish the exact entry identity after casting from Gaussian integers to complex numbers. Use the existing Mathlib Gaussian integer ring where possible.
3. **Prove the arithmetic gain.** Build the finite label set from grid index and normal source monomial. Use `Nat.choose` to split the coefficient, keeping $q_i^{\tau_i-\beta_i}$ in the integral row scalar. Expand by row multilinearity, zero out repeated-label determinants, and prove divisibility by the minimum supported exponent. Transport the nonzero Gaussian integer norm bound and scale back to the identical minor. Retain the $U/w_{\min}$ rounding loss in addition to the source row-weight rounding loss.
4. **Count the labels.** Prove injectivity of `fun (a,b) => 2*a+3*b` on `b ≤ 1` by parity. Bound the small-weight labels by the product of the grid, pole-degree range and the low-index count. Reuse [L138] and [L139] for the two simplex limits. Prove the dimension limit $4(m+1)KA^m\to0$, then obtain the eventual finite-cutoff inequality with its strict dimension margin.
5. **Assemble the contradiction.** Use `Parameters nuEff` and the floor-square limits of [L144], with the extra arithmetic label margin. Pick approximations above both the EPA thresholds and the common weight bound. Compare the two normalized bounds on an identical cofinal minor with the actual `nu` on the analytic side. Use the ordinary irrationality theorem and elementary nearest-integer rounding to justify the binary-exponent and digit consequences.

## Raw Mathlib endpoints

The following are the target propositions for the isolated specification. The design keeps the integral, the denominator decomposition, and the approximation exponents visible in the statement. Define helper quantities and their equivalences on the solution side. All three propositions elaborated under Lean 4.34.1 and the pinned Mathlib revision.

```lean
import Mathlib
open MeasureTheory

-- Eventual partly dyadic lower bound
#check (
  ∀ (delta nu : ℝ), 0 ≤ delta → delta < 1 → 1 + delta < nu →
    ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * 2 ^ n → (c : ℝ) ≤ (q : ℝ) ^ delta →
        (q : ℝ) ^ (-nu) <
          |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
            (p : ℝ) / (q : ℝ)|)

-- mu₂(Ω) = 1, with denominators counted as written
#check (
  sSup {nu : ℝ | 0 < nu ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
        (p : ℝ) / (2 : ℝ) ^ n| < (2 : ℝ) ^ (-(n : ℝ) * nu)} =
    (1 : ℝ))

-- v₂(Ω) = 0, expressing distance to the nearest integer via a witness
#check (
  sSup {v : ℝ | 0 ≤ v ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |(2 : ℝ) ^ n * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) -
        (p : ℝ)| < (2 : ℝ) ^ (-(n : ℝ) * v)} =
    (0 : ℝ))
```

Prove nonemptiness and boundedness of both sets before applying real supremum lemmas. Match the witness form of the last statement to nearest-integer distance after proving the exact scaling of the error. Irrationality ensures the binary digit expansion is unique.

## Axiom, fidelity, and kernel checks

- `Axioms.lean` should print the actual types and transitive axioms of all public endpoints, the entry identity, the divisibility bound, and the generalized finite analytic estimate. Check those axiom sets against `propext`, `Classical.choice`, and `Quot.sound`. Reject `sorryAx` or extra assumptions. Audit the actual exported closure and keep the upstream audit logs separate.
- `Controls.lean` should prove the exact five-row identity, the even clearing factors, the forced-collision two- and three-row examples, and the odd determinant from different source monomials. Include a zero-path control for `β ≰ α`, a genuine `nu = 0` analytic-interface instantiation with legal hypotheses, and a type-level check that the binary exponent uses denominator $2^n$ before reduction. Use proof-producing evaluation for closed fixtures. The negative control should prove nondivisibility explicitly.
- Run the pinned Lean kernel on a clean build, then compare each exported endpoint against the isolated specification using [Comparator](https://github.com/leanprover/comparator) or [con-leche in comparison mode](https://github.com/leanprover/con-leche). If a comparator input uses statement-only stubs, quarantine it outside the solution's build graph and never use any stub as a proof dependency. Check the full endpoint closure with at least one independent kernel, such as [Nanoda](https://github.com/ammkrn/nanoda_lib) or con-leche. Pin a checker and exporter compatible with Lean 4.34.1. If using a later toolchain's bundled comparator, first port the dependency and reverify both baseline and dyadic theorems on that pinned toolchain. Record checker and exporter revisions, exported theorem names, axiom outputs, hashes, exit codes and logs. Freeze the verified closure before any proof compression and repeat the checks on a compressed version. [Lean external kernel documentation](https://lean-lang.org/doc/reference/latest/External-Kernels/)

The Phase 1 controls run with `python3 scripts/verify_dyadic_controls.py` and use exact rational arithmetic. Their dimension and cutoff witnesses certify the numerical margins, conditional on the choice of weights, with the two approximation-exponent settings `(delta, nu) = (0, 3/2)` and `(1/4, 3/2)`.
