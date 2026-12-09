import LemniscateDyadic.Spec
import LemniscateDyadic
import LemniscateDyadic.Selection
import LemniscateDyadic.TwoSidedSmoke
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open MeasureTheory QuadraticPi OAI.PiExponent LemniscateDyadic
open Filter LemniscateDataConstruction LemniscateExponentConditional LemniscateSameMinorBound
open scoped BigOperators Topology

example :
  ∀ (δ ν : ℝ), 0 ≤ δ → δ < 1 → 1 + δ < ν →
    ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * 2 ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) <
          |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| :=
  omega_partly_dyadic

example :
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
    (2 : ℝ) ^ (-(1 + ε) * (n : ℝ)) <
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (2 : ℝ) ^ n| :=
  omega_pure_dyadic

example :
  sSup {ν : ℝ | 0 < ν ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
        (p : ℝ) / (2 : ℝ) ^ n| < (2 : ℝ) ^ (-(n : ℝ) * ν)} = (1 : ℝ) :=
  omega_dyadic_irrationality_exponent

example :
  sSup {v : ℝ | 0 ≤ v ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |(2 : ℝ) ^ n * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) -
        (p : ℝ)| < (2 : ℝ) ^ (-(n : ℝ) * v)} = (0 : ℝ) :=
  omega_dyadic_approximation_exponent

example (base : ℕ) (hb : 2 ≤ base) :
  ∀ (δ ν : ℝ), 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
      1 ≤ c → q = c * base ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
      (q : ℝ) ^ (-ν) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| :=
  omega_partly_base base hb

example (base : ℕ) (hb : 2 ≤ base) :
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
    (base : ℝ) ^ (-(1 + ε) * (n : ℝ)) <
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (base : ℝ) ^ n| :=
  omega_pure_base base hb

example (base : ℕ) (hb : 2 ≤ base) :
  sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
    |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
      (p : ℝ) / (base : ℝ) ^ n| < (base : ℝ) ^ (-(n : ℝ) * ν)} = (1 : ℝ) :=
  omega_base_irrationality_exponent base hb

example (base : ℕ) (hb : 2 ≤ base) :
  sSup {v : ℝ | 0 ≤ v ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
    |(base : ℝ) ^ n * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) -
      (p : ℝ)| < (base : ℝ) ^ (-(n : ℝ) * v)} = (0 : ℝ) :=
  omega_base_approximation_exponent base hb

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| :=
  omega_partly_smooth_finite_S S ε hε

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → q.primeFactors ⊆ S → ∀ p : ℤ,
      (q : ℝ) ^ (-(1 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| :=
  omega_pure_smooth_finite_S S ε hε

example (S : Finset ℕ) (hS : ∃ r ∈ S, Nat.Prime r) :
    sSup {ν : ℝ | 0 < ν ∧ ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ q.primeFactors ⊆ S ∧ ∃ p : ℤ,
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
        (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-ν)} = 1 :=
  omega_smooth_irrationality_exponent S hS

example (S : Finset ℕ) (hS : ∃ r ∈ S, Nat.Prime r) :
    sSup {v : ℝ | 0 ≤ v ∧ ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ q.primeFactors ⊆ S ∧ ∃ p : ℤ,
      |(q : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) -
        (p : ℝ)| < (q : ℝ) ^ (-v)} = 0 :=
  omega_smooth_approximation_exponent S hS

-- The mixed profile is covered by a power of six. Both single-prime covers fail.
example :
    (2 ^ 5 * 3 ^ 3 : ℕ) ∣ 6 ^ 5 ∧
      (∀ n : ℕ, ¬ (2 ^ 5 * 3 ^ 3 : ℕ) ∣ 2 ^ n) ∧
      (∀ n : ℕ, ¬ (2 ^ 5 * 3 ^ 3 : ℕ) ∣ 3 ^ n) := by
  refine ⟨by decide, fun n hd => ?_, fun n hd => ?_⟩
  · have h3 : Nat.Prime 3 := by decide
    exact (by decide : ¬ 3 ∣ (2 : ℕ)) (h3.dvd_of_dvd_pow (dvd_trans (by decide) hd))
  · have h2 : Nat.Prime 2 := by decide
    exact (by decide : ¬ 2 ∣ (3 : ℕ)) (h2.dvd_of_dvd_pow (dvd_trans (by decide) hd))

example : FinitePrimes.smoothPart {2, 3} (2 ^ 5 * 3 ^ 3 * 7) = 2 ^ 5 * 3 ^ 3 := by
  decide +kernel

-- The empty set has no smooth denominator at or above the cutoff two.
example : ¬ ∃ q : ℕ, 2 ≤ q ∧ q.primeFactors ⊆ ∅ := by
  rintro ⟨q, hq, hsub⟩
  have h := Nat.primeFactors_eq_empty.mp (Finset.subset_empty.mp hsub)
  omega

-- The strict pure-smooth lower bound fails at exponent one beyond every cutoff.
example (Q : ℕ) :
    ∃ q : ℕ, Q ≤ q ∧ q.primeFactors ⊆ ({2, 3} : Finset ℕ) ∧ ∃ p : ℤ,
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
        (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-1 : ℝ) := by
  let q := (6 : ℕ) ^ (Q + 1)
  have hq : Q ≤ q := (Nat.le_succ Q).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ (6 : ℕ)) _))
  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast (pow_pos (by decide : 0 < (6 : ℕ)) (Q + 1))
  obtain ⟨p, hp⟩ := Binary.sharp_base
    (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) (q : ℝ) hqR 1
  refine ⟨q, hq, ?_, p, ?_⟩
  · change ((6 : ℕ) ^ (Q + 1)).primeFactors ⊆ {2, 3}
    rw [Nat.primeFactors_pow _ (Nat.succ_ne_zero _)]
    decide +kernel
  · simpa only [pow_one, Nat.cast_one] using hp

-- Floor rounding defeats an eventual strict lower bound at exponent one.
example (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (2 : ℝ) ^ n| <
        (2 : ℝ) ^ (-(n : ℝ)) :=
  ⟨N, le_rfl, Binary.sharp _ N⟩

-- Scaled Dirichlet approximation on the written dyadic denominator.
private theorem dirichlet_at_dyadic_index (x : ℝ) (n : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ p : ℤ, ∃ f : ℕ, 0 < f ∧
      (f : ℝ) ≤ ((f * 2 ^ n : ℕ) : ℝ) ^ δ ∧
      |x - (p : ℝ) / ((f * 2 ^ n : ℕ) : ℝ)| < ((f * 2 ^ n : ℕ) : ℝ) ^ (-(1 + δ)) := by
  let X := (2 : ℝ) ^ n
  have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let Y := X ^ (δ / (1 - δ))
  have hY : 1 ≤ Y := Real.one_le_rpow hX (div_nonneg hδ (by linarith))
  let M := ⌊Y⌋₊
  have hM : 0 < M := Nat.succ_le_iff.mp (Nat.le_floor (by simpa using hY))
  obtain ⟨p, f, hf, hfM, hclose⟩ := Real.exists_int_int_abs_mul_sub_le (X * x) hM
  let c := f.toNat
  have hc : 0 < c := by dsimp [c]; omega
  have hcF : (c : ℝ) = (f : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hf.le
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hcM : c ≤ M := by dsimp [c]; omega
  have hcY : (c : ℝ) ≤ Y := (by exact_mod_cast hcM : (c : ℝ) ≤ M).trans
    (Nat.floor_le (zero_lt_one.trans_le hY).le)
  have hce := Real.rpow_le_rpow hcR.le hcY (show 0 ≤ 1 - δ by linarith)
  have hYpow : Y ^ (1 - δ) = X ^ δ := by
    dsimp only [Y]
    rw [← Real.rpow_mul hX0.le]
    congr 1
    field_simp [show 1 - δ ≠ 0 by linarith]
  rw [hYpow] at hce
  have hco : (c : ℝ) ≤ ((c : ℝ) * X) ^ δ := by
    have hmul := mul_le_mul_of_nonneg_left hce (Real.rpow_nonneg hcR.le δ)
    rw [← Real.rpow_add hcR, show δ + (1 - δ) = 1 by ring, Real.rpow_one,
      ← Real.mul_rpow hcR.le hX0.le] at hmul
    exact hmul
  have hqy : ((c : ℝ) * X) ^ δ ≤ Y := by
    have hmul := mul_le_mul_of_nonneg_right hcY hX0.le
    have hpow := Real.rpow_le_rpow (mul_nonneg hcR.le hX0.le) hmul hδ
    have heq : (Y * X) ^ δ = Y := by
      dsimp only [Y]
      conv_lhs => arg 1; arg 2; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hX0, ← Real.rpow_mul hX0.le]
      congr 1
      field_simp [show 1 - δ ≠ 0 by linarith]
      ring
    exact hpow.trans_eq heq
  have hMY : Y < (M : ℝ) + 1 := Nat.lt_floor_add_one Y
  have hclose' : |((c : ℝ) * X) * x - p| ≤ 1 / ((M : ℝ) + 1) := by
    rw [hcF, mul_assoc]
    exact hclose
  have hq0 := mul_pos hcR hX0
  have he : |x - (p : ℝ) / ((c : ℝ) * X)| < ((c : ℝ) * X) ^ (-(1 + δ)) := by
    have hlt := hclose'.trans_lt (one_div_lt_one_div_of_lt (zero_lt_one.trans_le hY) hMY)
    have hle := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hq0 δ) hqy
    have hbound := hlt.trans_le hle
    have hrewrite : ((c : ℝ) * X) * x - p =
        ((c : ℝ) * X) * (x - (p : ℝ) / ((c : ℝ) * X)) := by field_simp
    rw [hrewrite, abs_mul, abs_of_pos hq0] at hbound
    have hdiv := (lt_div_iff₀ hq0).mpr (by simpa only [mul_comm] using hbound :
      |x - (p : ℝ) / ((c : ℝ) * X)| * ((c : ℝ) * X) < 1 / ((c : ℝ) * X) ^ δ)
    have hEq : 1 / ((c : ℝ) * X) ^ δ / ((c : ℝ) * X) =
        ((c : ℝ) * X) ^ (-(1 + δ)) := by
      rw [one_div, ← Real.rpow_neg hq0.le]
      conv_lhs => arg 2; rw [← Real.rpow_one ((c : ℝ) * X)]
      rw [← Real.rpow_sub hq0]
      congr 1; ring
    exact hEq ▸ hdiv
  exact ⟨p, c, hc, by simpa [X, Nat.cast_mul, Nat.cast_pow] using hco,
    by simpa [X, Nat.cast_mul, Nat.cast_pow] using he⟩

-- The partly dyadic lower bound fails at exponent 1 + δ beyond every cutoff.
example (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (Q : ℕ) :
    ∃ (p : ℤ) (c n : ℕ), 1 ≤ c ∧ Q ≤ c * 2 ^ n ∧
      (c : ℝ) ≤ ((c * 2 ^ n : ℕ) : ℝ) ^ δ ∧
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
        (p : ℝ) / ((c * 2 ^ n : ℕ) : ℝ)| < ((c * 2 ^ n : ℕ) : ℝ) ^ (-(1 + δ)) := by
  obtain ⟨p, c, hc, hco, herr⟩ := dirichlet_at_dyadic_index
    (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) Q δ hδ hδ1
  exact ⟨p, c, Q, hc, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hc), hco, herr⟩

-- In the five-row fixture the two clearing factors are both even.
example : Nat.lcmUpto 5 = 60 ∧ Nat.lcmUpto 6 = 60 ∧ 2 ∣ Nat.lcmUpto 5 ∧ 2 ∣ Nat.lcmUpto 6 := by
  decide

-- Evaluate only the coefficients used by the five selected rows.
private def jetMul (f g : ℕ → GaussianInt) (k : ℕ) : GaussianInt :=
  ((List.range (k + 1)).map (fun j => f j * g (k - j))).sum

private def jetPow (f : ℕ → GaussianInt) : ℕ → ℕ → GaussianInt
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 => jetMul f (jetPow f n)

private def clearedJet {m : ℕ} (L e q β α : Fin m → ℕ)
    (z : Fin m → GaussianInt) (ell : ℕ → GaussianInt) (k a b : ℕ) : GaussianInt :=
  let normal : ℕ → GaussianInt := fun j => if j = 2 * a + b then (-1) ^ a else 0
  let factor (i : Fin m) :=
    (L i : GaussianInt) ^ (e i - (α i - β i)) * ((α i).choose (β i) : GaussianInt)
  let shifted (i : Fin m) (j : ℕ) :=
    if j = 0 then (L i : GaussianInt) * z i else (q i : GaussianInt) * ell j
  let jets := List.ofFn (fun i => jetPow (shifted i) (α i - β i))
  (List.ofFn factor).prod * (jets.foldl jetMul normal) k

private def fixture5 (r s : Fin 5) (tagged : Bool) : GaussianInt :=
  let k : ℕ := (![0, 2, 1, 5, 2] : Fin 5 → ℕ) r
  let z : GaussianInt := (![1, 1, ⟨0, 1⟩, ⟨1, 1⟩, 0] : Fin 5 → GaussianInt) r
  let β : Fin 2 → ℕ := (![![0, 0], ![1, 0], ![0, 1], ![0, 0], ![0, 0]] : Fin 5 → _) r
  let a : ℕ := (![0, 1, 0, 0, 0] : Fin 5 → ℕ) s
  let b : ℕ := (![0, 0, 1, 0, 0] : Fin 5 → ℕ) s
  let α : Fin 2 → ℕ := (![![1, 1], ![2, 0], ![0, 2], ![2, 1], ![2, 2]] : Fin 5 → _) s
  let p : Fin 2 → GaussianInt := ![5, 11]
  let q : Fin 2 → ℕ := ![68, 200]
  let e : Fin 2 → ℕ := ![8, 6]
  let ell : ℕ → GaussianInt := fun j => if j = 1 then -60 else if j = 5 then -36 else 0
  let normal : ℕ → GaussianInt := fun j => if j = 2 * a + b then (-1) ^ a else 0
  let entry (g : Fin 2 → ℕ → GaussianInt) (d : Fin 2 → ℕ) :=
    jetMul normal (jetMul (jetPow (g 0) (d 0)) (jetPow (g 1) (d 1))) k
  if tagged then
    let term (τ : Fin 2 → ℕ) :=
      let σ (i : Fin 2) := (q i : GaussianInt) ^ (τ i - β i) * 60 ^ β i *
        ((τ i).choose (β i) : GaussianInt)
      let v (i : Fin 2) := (60 : GaussianInt) ^ (e i - τ i) *
        ((α i).choose (τ i) : GaussianInt) * (z * p i) ^ (α i - τ i)
      σ 0 * σ 1 * entry (fun _ => ell) (fun i => τ i - β i) * v 0 * v 1
    ((List.range 3).map fun i => ((List.range 3).map fun j => term ![i, j]).sum).sum
  else
    clearedJet (fun _ => 60) e q β α (fun i => z * p i) ell k a b

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example (r s : Fin 5) : fixture5 r s false = fixture5 r s true := by
  fin_cases r <;> fin_cases s <;> decide +kernel

-- A transverse degree below the differentiation index contributes zero.
example (d : ClearedData 1) :
    rowCoeff d (fun _ => 1) 0 0 0 (fun _ => 1) (fun _ => 0) = 0 :=
  rowCoeff_eq_zero _ _ _ _ _ _ _ (fun h => by simpa using h 0)

-- Cleared entries at grid point 1 for (a,b) = (0,0) and (1,0),
-- with p = 3, q = 4, L = 1 and derivative orders 0 and 2.
example :
    let M : Matrix (Fin 2) (Fin 2) GaussianInt := fun r s =>
      clearedJet (m := 1) (fun _ => 1) (fun _ => 10) (fun _ => 4) (fun _ => 0) (fun _ => 1)
        (fun _ => 3) (fun j => if j = 1 then -1 else 0) (2 * r.val) s.val 0
    M.det = -9 ∧ ¬ (2 : GaussianInt) ∣ M.det := by
  intro M
  have h : M.det = -9 := by
    rw [Matrix.det_fin_two]
    decide +kernel
  refine ⟨h, ?_⟩
  rw [h]
  rintro ⟨z, hz⟩
  have hr : (-9 : ℤ) = 2 * z.re := by
    simpa [Zsqrtd.re_mul] using congrArg Zsqrtd.re hz
  omega

-- Two and three rows above a single normal monomial force distinct labels.
example :
    let M : Matrix (Fin 2) (Fin 2) GaussianInt := fun r s =>
      clearedJet (m := 1) (fun _ => 2) (fun _ => 9) (fun _ => 4) (fun _ => 0)
        (fun _ => s.val + 1) (fun _ => 5) (fun j => if j = 1 then -2 else 0) r.val 0 0
    M.det ≠ 0 ∧ (2 : GaussianInt) ^ 2 ∣ M.det := by
  intro M
  have h : M.det = -26214400 := by
    rw [Matrix.det_fin_two]
    decide +kernel
  rw [h]
  exact ⟨by decide, ⟨-6553600, by decide⟩⟩

-- The two rows require distinct additive labels. With q = base² their
-- exact nonzero determinant carries the resulting base² factor in ℤ[i].
private def baseFixture (base : ℕ) : Matrix (Fin 2) (Fin 2) GaussianInt := fun r s =>
  clearedJet (m := 1) (fun _ => 2) (fun _ => 2) (fun _ => base ^ 2) (fun _ => 0)
    (fun _ => s.val + 1) (fun _ => 5) (fun j => if j = 1 then -2 else 0) r.val 0 0

example : (baseFixture 2).det = -1600 ∧ (baseFixture 2).det ≠ 0 ∧
    (2 : GaussianInt) ^ 2 ∣ (baseFixture 2).det := by
  rw [Matrix.det_fin_two (baseFixture 2)]
  exact ⟨by decide +kernel, by decide +kernel, ⟨-400, by decide +kernel⟩⟩

example : (baseFixture 3).det = -3600 ∧ (baseFixture 3).det ≠ 0 ∧
    (3 : GaussianInt) ^ 2 ∣ (baseFixture 3).det := by
  rw [Matrix.det_fin_two (baseFixture 3)]
  exact ⟨by decide +kernel, by decide +kernel, ⟨-400, by decide +kernel⟩⟩

example : (baseFixture 5).det = -10000 ∧ (baseFixture 5).det ≠ 0 ∧
    (5 : GaussianInt) ^ 2 ∣ (baseFixture 5).det := by
  rw [Matrix.det_fin_two (baseFixture 5)]
  exact ⟨by decide +kernel, by decide +kernel, ⟨-400, by decide +kernel⟩⟩

example : (baseFixture 6).det = -14400 ∧ (baseFixture 6).det ≠ 0 ∧
    (6 : GaussianInt) ^ 2 ∣ (baseFixture 6).det := by
  rw [Matrix.det_fin_two (baseFixture 6)]
  exact ⟨by decide +kernel, by decide +kernel, ⟨-400, by decide +kernel⟩⟩

example : (baseFixture 10).det = -40000 ∧ (baseFixture 10).det ≠ 0 ∧
    (10 : GaussianInt) ^ 2 ∣ (baseFixture 10).det := by
  rw [Matrix.det_fin_two (baseFixture 10)]
  exact ⟨by decide +kernel, by decide +kernel, ⟨-400, by decide +kernel⟩⟩

example :
    let M : Matrix (Fin 3) (Fin 3) GaussianInt := fun r s =>
      clearedJet (m := 1) (fun _ => 2) (fun _ => 9) (fun _ => 4) (fun _ => 0)
        (fun _ => s.val + 1) (fun _ => ⟨5, 5⟩) (fun j => if j = 1 then -2 else 0) r.val 0 0
    M.det = ⟨2147483648000, -2147483648000⟩ ∧ (2 : GaussianInt) ^ 6 ∣ M.det := by
  intro M
  have h : M.det = ⟨2147483648000, -2147483648000⟩ := by
    rw [Matrix.det_fin_three]
    decide +kernel
  rw [h]
  exact ⟨rfl, ⟨⟨33554432000, -33554432000⟩, by decide⟩⟩

-- Actual exponent zero can be used with scalar data indexed strictly above two.
example :
    ∃ d : ScalarData 3 fixedCost,
      let q : Fin d.B.m → ℕ := fun _ => 2
      let p : Fin d.B.m → ℤ := fun _ => ⌊2 * Lemniscate.Omega⌋
      ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ᶠ H : ℕ in atTop, ∀ S : ℕ, (H : ℝ) ≤ (S : ℝ) * (d.B.v0 : ℝ) →
          ∀ selection : Row d q H → Column d q H,
            (minor d p q S H selection).det ≠ 0 →
              Real.log ‖(minor d p q S H selection).det‖ / (rowCount d q H * H) ≤
                analyticCost d 0 (Real.log 2) + err H + max (-collisionRate d q H) 0 := by
  obtain ⟨d⟩ := LemniscateDataConstruction.exists_scalarData 3 fixedCost (by norm_num) fixedCost_nonneg
  refine ⟨d, ?_⟩
  let q : Fin d.B.m → ℕ := fun _ => 2
  let p : Fin d.B.m → ℤ := fun _ => ⌊2 * Lemniscate.Omega⌋
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw (i : Fin d.B.m) : Real.log 2 ≤ MatrixArithmetic.logWeights q i := Nat.le_ceil _
  have he (i : Fin d.B.m) :
      |Lemniscate.Omega - (p i : ℝ) / (q i : ℝ)| ≤ (q i : ℝ) ^ (-(0 : ℝ)) := by
    have h₀ := Int.floor_le (2 * Lemniscate.Omega)
    have h₁ := Int.lt_floor_add_one (2 * Lemniscate.Omega)
    simp only [p, q, Nat.cast_ofNat, neg_zero, Real.rpow_zero]
    rw [abs_of_nonneg (by linarith)]
    linarith
  simpa only [neg_zero, zero_mul] using
    eventual_analytic_bound 0 le_rfl d p q (Real.log 2) (fun _ => le_rfl) hlog hw he

example := twosided_smoke

-- The EPA supplies actual nonzero selected minors with both extractions active.
set_option maxHeartbeats 500000 in
example :
    ∃ d : ScalarData 3 fixedCost, ∃ (p : Fin d.B.m → ℤ) (q : Fin d.B.m → ℕ),
      ∀ L : ℕ, ∃ H : ℕ, L ≤ H ∧ ∃ S : ℕ, ∃ selection : Row d q H → Column d q H,
        (minor d p q S H selection).det ≠ 0 ∧
          (10 : Gaussian) ∣
            (clearedMinor (N := d.N) S (w0 := (d.B.w0 : ℝ)) (v0 := (d.B.v0 : ℝ))
              (theta := (d.B.theta : ℝ)) (1 / (d.B.theta : ℝ)) (H : ℝ) p (q := q) selection).det := by
  classical
  obtain ⟨d, hd, hn⟩ := exists_scalarData_twoSided 3 fixedCost (by norm_num) fixedCost_nonneg
  obtain ⟨T, hT⟩ := LemniscateUnconditionalMinors.cofinal_minors d.B d.N d.square
  obtain ⟨p, q, hpq, hthreshold, _⟩ :=
    exists_tuple_above_thresholds d.B.m T 0 (fun p q => p = 5 ∧ 2 ∣ q) (by
      intro Q
      exact ⟨5, 2 * (Q + 1), by omega, rfl, dvd_mul_right _ _⟩)
  have hq (i : Fin d.B.m) := (hpq i).1
  have hp (i : Fin d.B.m) : p i ≠ 0 := by rw [(hpq i).2.1]; norm_num
  choose c hc using fun i => (hpq i).2.2
  have hc' (i : Fin d.B.m) : q i = c i * 2 ^ (1 : ℕ) := by simpa [mul_comm] using hc i
  have hp' (i : Fin d.B.m) : p i = (1 : ℤ) * 5 ^ (1 : ℕ) := by simp [(hpq i).2.1]
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((eventually_cheap_label_card d q hq hd).and (eventually_cheap_numerator_label_card d q hq hn))
  refine ⟨d, p, q, fun L => ?_⟩
  obtain ⟨H, hH₀, hH, S, _, selection, _, hdet⟩ :=
    hT p q hp hq hthreshold (1 / (d.B.theta : ℝ)) le_rfl (max L ⌈L₀⌉₊)
  have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
  have hLH : L₀ ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hH₀)
  have hθ : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  have hv : 0 < (d.B.v0 : ℝ) := by exact_mod_cast d.B.v0_pos
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hx : (d.B.theta : ℝ) < (d.P.A : ℝ) * (1 - d.P.eta) := by
    have hg := d.P.gap_pos
    rw [← d.theta_eq] at hg
    have ht : (d.B.theta : ℝ) < 1 := by exact_mod_cast d.B.theta_lt_one
    linarith
  let w := MatrixArithmetic.logWeights q
  have hw (i : Fin d.B.m) : 0 < w i := MatrixArithmetic.ceil_log_weight_pos (hq i)
  have hM : 0 < (Fintype.card (Row d q H) : ℝ) := by
    exact_mod_cast LemniscateAnalyticRowData.row_card_pos d q H hq hHR
  have hone {J : Type} [Fintype J] (τ : J → Fin d.B.m → ℕ)
      (hcap : (Fintype.card {t : J // weight w (τ t) ≤ (d.P.A : ℝ) * H} : ℝ) ≤
        d.P.eta * rowCount d q H)
      (g : Row d q H → J) (hg : Function.Injective g)
      (hs : ∀ r i, r.2.1 i.succ ≤ τ (g r) i) :
      1 ≤ ∑ r, exponent (fun _ => 1) (fun i => r.2.1 i.succ) (τ (g r)) := by
    by_contra! h
    have he (r : Row d q H) (i : Fin d.B.m) : τ (g r) i = r.2.1 i.succ := by
      have h₁ := Finset.single_le_sum (f := fun r : Row d q H =>
        exponent (fun _ => 1) (fun i => r.2.1 i.succ) (τ (g r)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have h₂ := Finset.single_le_sum (f := fun i : Fin d.B.m => τ (g r) i - r.2.1 i.succ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [exponent, one_mul] at h₁ h
      have := hs r i
      omega
    have hsum := assignment_weight_lower g hg (fun t => weight w (τ t))
      (fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
      (mul_nonneg d.P.A_pos.le hHR.le) hcap
    simp only [weight, he] at hsum
    have hsum' : (∑ r : Row d q H, ∑ i, w i * (r.2.1 i.succ : ℝ)) ≤
        (Fintype.card (Row d q H) : ℝ) * ((H : ℝ) * (d.B.theta : ℝ)) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
        (Finset.sum_le_sum (s := Finset.univ) (fun r (_ : r ∈ Finset.univ) =>
          MatrixArithmetic.row_weighted_cost_le hv hθ hw (r : Row d q H)))
    have hstrict := mul_lt_mul_of_pos_left hx (mul_pos hM hHR)
    nlinarith only [hsum, hsum', hstrict]
  have hq2 := cleared_minor_denominator_power (S := S) (F := 1 / (d.B.theta : ℝ))
    (N := d.N) (w0 := (d.B.w0 : ℝ)) (v0 := (d.B.v0 : ℝ)) (theta := (d.B.theta : ℝ))
    2 p q c (fun _ => 1) hq hc' hw0 selection 1
    (hone (fun t : Label d.N (d.B.w0 : ℝ) w H => LemniscateDeterminant.additiveDegree t.2)
      (hL₀ H hLH).1)
  have hp5 := cleared_minor_numerator_power (S := S) (F := 1 / (d.B.theta : ℝ))
    (N := d.N) (w0 := (d.B.w0 : ℝ)) (v0 := (d.B.v0 : ℝ)) (theta := (d.B.theta : ℝ))
    5 p (fun _ => 1) q (fun _ => 1) hq hp' hw0 hv hθ selection 1
    (hone (fun t : NumeratorLabel (d.B.v0 : ℝ) w H => t.2.val) (hL₀ H hLH).2)
  refine ⟨H, (le_max_left _ _).trans hH₀, S, selection, hdet, ?_⟩
  have hprod := rational_prime_power_product_dvd {2, 5} (fun _ => 1)
    (clearedMinor (N := d.N) S (w0 := (d.B.w0 : ℝ)) (v0 := (d.B.v0 : ℝ))
              (theta := (d.B.theta : ℝ)) (1 / (d.B.theta : ℝ)) (H : ℝ) p (q := q) selection).det
    (by intro b hb; simp at hb; rcases hb with rfl | rfl <;> decide)
    (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact hq2; exact hp5)
  have h10 : (∏ b ∈ ({2, 5} : Finset ℕ), (b : Gaussian) ^ (1 : ℕ)) = 10 := by
    rw [Finset.prod_insert (by decide), Finset.prod_singleton, pow_one, pow_one, ← Nat.cast_mul]
    rfl
  rw [h10] at hprod
  exact hprod

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 → Nat.Coprime p.natAbs q →
      ((∏ b ∈ S, b ^ p.natAbs.factorization b : ℕ) : ℝ) *
        ((∏ b ∈ S, b ^ q.factorization b : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| :=
  omega_twosided_ridout_reduced S ε hε

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      ((∏ b ∈ S, b ^ p.natAbs.factorization b : ℕ) : ℝ) *
        ((∏ b ∈ S, b ^ q.factorization b : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| :=
  omega_twosided_ridout_nonzero S ε hε

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      p.natAbs.primeFactors ⊆ S → q.primeFactors ⊆ S →
      (q : ℝ) ^ (-ε) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| :=
  omega_S_unit_ridout S ε hε

-- Milestone 5A statement fidelity, using only Mathlib expressions.
local notation "digit[" b "," x "," j "]" =>
  (⌊(b : ℝ) ^ (j + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ j * x⌋)
local notation "radixProd[" b "," n "]" => (∏ j ∈ Finset.range n, b j)
local notation "radixDigit[" b "," x "," j "]" =>
  (⌊((radixProd[b, j + 1] : ℕ) : ℝ) * x⌋ - (b j : ℤ) * ⌊((radixProd[b, j] : ℕ) : ℝ) * x⌋)

example :
    Irrational (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) :=
  omega_irrational

example (S : Finset ℕ) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    Tendsto (fun k : ℕ =>
      Real.log ((∏ r ∈ S, r ^ (x.convergent k).den.factorization r : ℕ) : ℝ) /
        Real.log ((x.convergent k).den : ℝ)) atTop (𝓝 0) :=
  omega_convergent_smooth_content S

example (ℓ : ℕ) (hℓ : ℓ.Prime) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    Tendsto (fun k : ℕ =>
      ((x.convergent k).den.factorization ℓ : ℝ) / Real.log ((x.convergent k).den : ℝ))
      atTop (𝓝 0) :=
  omega_convergent_valuation ℓ hℓ

example (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      (∀ j < L, digit[b, x, i + j] = digit[b, x, i + s + j]) →
      (L : ℝ) < s + ε * ((i + s : ℕ) : ℝ) :=
  omega_equal_block_separation b hb ε hε

example (b : ℕ) (hb : 2 ≤ b) (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ¬ (∀ j : ℕ, j + k < ⌈ε * (n : ℝ)⌉₊ → digit[b, x, n + j] = digit[b, x, n + j + k]) :=
  omega_fixed_period_digit_bound b hb K ε hε

example (b : ℕ) (hb : 2 ≤ b) (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ∀ w : ℕ → ℤ, Function.Periodic w k →
        ¬ (∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[b, x, n + j] = w j) :=
  omega_fixed_period_word_bound b hb K ε hε

example (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (¬ ∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[b, x, n + j] = 0) ∧
      (¬ ∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[b, x, n + j] = (b : ℤ) - 1) :=
  omega_base_digit_runs b hb ε hε

example (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (¬ ∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[2, x, n + j] = 0) ∧
      (¬ ∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[2, x, n + j] = 1) :=
  omega_dyadic_digit_runs ε hε

example (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ¬ (∀ j : ℕ, j + k < ⌈ε * (n : ℝ)⌉₊ → digit[2, x, n + j] = digit[2, x, n + j + k]) :=
  omega_dyadic_fixed_period_digit_bound K ε hε

example (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ∀ w : ℕ → ℤ, Function.Periodic w k →
        ¬ (∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[2, x, n + j] = w j) :=
  omega_dyadic_fixed_period_word_bound K ε hε

example (b : ℕ → ℕ) (hb : ∀ j, 2 ≤ b j) (S : Finset ℕ)
    (hco : Tendsto (fun n : ℕ =>
      Real.log ((radixProd[b, n] / ∏ r ∈ S, r ^ (radixProd[b, n]).factorization r : ℕ) : ℝ) /
        Real.log ((radixProd[b, n] : ℕ) : ℝ)) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ,
      ((∀ j < L, radixDigit[b, x, n + j] = 0) ∨
        (∀ j < L, radixDigit[b, x, n + j] = (b (n + j) : ℤ) - 1)) →
      Real.log (((radixProd[b, n + L] : ℕ) : ℝ) / ((radixProd[b, n] : ℕ) : ℝ)) <
        ε * Real.log ((radixProd[b, n] : ℕ) : ℝ) :=
  omega_unbounded_mixed_radix_runs b hb S hco ε hε

example (u : ℚ) (hu : u ≠ 0) (v : ℚ)
    (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) +
          v - (p : ℝ) / q| :=
  omega_affine_partly_smooth_finite_S u hu v S ε hε

example (u : ℚ) (hu : u ≠ 0) (v : ℚ)
    (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → q.primeFactors ⊆ S → ∀ p : ℤ,
      (q : ℝ) ^ (-(1 + ε)) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) +
          v - (p : ℝ) / q| :=
  omega_affine_pure_smooth_finite_S u hu v S ε hε

example (u : ℚ) (hu : u ≠ 0) (v : ℚ)
    (b : ℕ) (hb : 2 ≤ b) :
    ∀ (δ ν : ℝ), 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * b ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) <
          |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) +
            v - (p : ℝ) / q| :=
  omega_affine_partly_base u hu v b hb

example (u : ℚ) (hu : u ≠ 0) (v : ℚ)
    (b : ℕ) (hb : 2 ≤ b) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      (b : ℝ) ^ (-(1 + ε) * (n : ℝ)) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) +
          v - (p : ℝ) / (b : ℝ) ^ n| :=
  omega_affine_pure_base u hu v b hb

example (u : ℚ) (hu : u ≠ 0)
    (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
        ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) - (p : ℝ) / q| :=
  omega_mul_rat_twosided_ridout_nonzero u hu S ε hε

example (u : ℚ) (hu : u ≠ 0)
    (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 → Nat.Coprime p.natAbs q →
      ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
        ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) - (p : ℝ) / q| :=
  omega_mul_rat_twosided_ridout_reduced u hu S ε hε

example (u : ℚ) (hu : u ≠ 0)
    (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      p.natAbs.primeFactors ⊆ S → q.primeFactors ⊆ S →
      (q : ℝ) ^ (-ε) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) - (p : ℝ) / q| :=
  omega_mul_rat_S_unit_ridout u hu S ε hε

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
        ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / q| :=
  omega_half_twosided_ridout S ε hε

-- The first fractional digit has index zero. The two blocks of 0.1717… start at 0 and 2.
example :
    digit[(10 : ℕ), (17 / 99 : ℝ), (0 : ℕ)] = 1 ∧
    digit[(10 : ℕ), (17 / 99 : ℝ), (1 : ℕ)] = 7 ∧
    digit[(10 : ℕ), (17 / 99 : ℝ), (2 : ℕ)] = 1 ∧
    digit[(10 : ℕ), (17 / 99 : ℝ), (3 : ℕ)] = 7 := by
  norm_num

-- Yu's numerator is the difference of the two prefixes, with denominator 10^0 (10^2 - 1).
example :
    (10 : ℕ) ^ 0 * (10 ^ 2 - 1) = 99 ∧
    ⌊(10 : ℝ) ^ (2 : ℕ) * (17 / 99)⌋ - ⌊(10 : ℝ) ^ (0 : ℕ) * (17 / 99)⌋ = (17 : ℤ) := by
  norm_num

-- A maximal run can attain the endpoint of the closed approximation interval.
example :
    let b := fun j : ℕ => j + 2
    radixDigit[b, (23 / 24 : ℝ), (0 : ℕ)] = 1 ∧
    radixDigit[b, (23 / 24 : ℝ), (1 : ℕ)] = 2 ∧
    radixDigit[b, (23 / 24 : ℝ), (2 : ℕ)] = 3 ∧
    |(23 / 24 : ℝ) - 1| = 1 / ((radixProd[b, 3] : ℕ) : ℝ) := by
  norm_num [Finset.prod_range_succ]

-- The affine rescaling keeps the denominator positive when both the multiplier
-- and the written numerator are negative, and includes the translation in the numerator.
example (x : ℝ) :
    |((-3 / 2 : ℚ) : ℝ) * x + ((1 / 7 : ℚ) : ℝ) - (-5 : ℤ) / (11 : ℝ)| =
      (3 / 2 : ℝ) * |x - 92 / 231| := by
  rw [← abs_of_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ)), ← abs_mul, ← abs_neg]
  congr 1
  norm_num
  ring

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
        ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹ - (p : ℝ) / q| :=
  omega_inv_twosided_ridout_nonzero S ε hε

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 → Nat.Coprime p.natAbs q →
      ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
        ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹ - (p : ℝ) / q| :=
  omega_inv_twosided_ridout_reduced S ε hε

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      p.natAbs.primeFactors ⊆ S → q.primeFactors ⊆ S →
      (q : ℝ) ^ (-ε) <
        |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹ - (p : ℝ) / q| :=
  omega_inv_S_unit_ridout S ε hε

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹ - (p : ℝ) / q| :=
  omega_inv_partly_smooth_finite_S S ε hε

example (b : ℕ) (hb : 2 ≤ b) :
    ∀ (δ ν : ℝ), 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * b ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) <
          |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹ - (p : ℝ) / q| :=
  omega_inv_partly_base b hb

example (b : ℕ) (hb : 2 ≤ b) :
    let x := (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹
    sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |x - (p : ℝ) / (b : ℝ) ^ n| < (b : ℝ) ^ (-(n : ℝ) * ν)} = (1 : ℝ) :=
  omega_inv_base_irrationality_exponent b hb

example (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    let x := (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹
    let digit := fun j : ℕ => ⌊(b : ℝ) ^ (j + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ j * x⌋
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      (∀ j < L, digit (i + j) = digit (i + s + j)) →
      (L : ℝ) < s + ε * ((i + s : ℕ) : ℝ) :=
  omega_inv_equal_block_separation b hb ε hε

example (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∀ᶠ k : ℕ in atTop,
      let q := (x.convergent k).den
      let p := (x.convergent k).num
      let sp := ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ)
      let sq := ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ)
      ((x.convergent (k + 1)).den : ℝ) * sp * sq < (q : ℝ) ^ (1 + ε) ∧
      ∃ a : ℤ, (GenContFract.of x).partDens.get? k = some (a : ℝ) ∧
        (a : ℝ) * sp * sq < (q : ℝ) ^ ε :=
  omega_convergent_coupled_smooth_decay S ε hε

example (S : Finset ℕ) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    Tendsto (fun k : ℕ =>
      Real.log ((∏ r ∈ S, r ^ (x.convergent k).num.natAbs.factorization r : ℕ) : ℝ) /
        Real.log ((x.convergent k).den : ℝ)) atTop (𝓝 0) :=
  omega_convergent_numerator_smooth_content S

example (ℓ : ℕ) (hℓ : ℓ.Prime) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    Tendsto (fun k : ℕ =>
      ((x.convergent k).num.natAbs.factorization ℓ : ℝ) / Real.log ((x.convergent k).den : ℝ))
      atTop (𝓝 0) :=
  omega_convergent_numerator_valuation ℓ hℓ

example (S : Finset ℕ) (a b : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ u v : ℕ, 0 < u → 0 < v → H ≤ max u v →
      u.primeFactors ⊆ S → v.primeFactors ⊆ S →
      ((max u v : ℕ) : ℝ) ^ (1 - ε) <
        |(a : ℝ) * (u : ℝ) - (b : ℝ) * (v : ℝ) *
          (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))| :=
  omega_S_unit_linear_form_diverges S a b ha hb ε hε

example (S : Finset ℕ)
    (hS : ∃ r ∈ S, Nat.Prime r) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    sSup {ν : ℝ | ∀ Q : ℕ, ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Q ≤ v ∧
      u.primeFactors ⊆ S ∧ v.primeFactors ⊆ S ∧
      |x - (u : ℝ) / (v : ℝ)| < (v : ℝ) ^ (-ν)} = 0 :=
  omega_S_unit_approximation_exponent_zero S hS

example (w : ℕ → ℤ)
    (hsep : ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      (∀ j < L, w (i + j) = w (i + s + j)) →
      (L : ℝ) < s + (1 / 7 : ℝ) * ((i + s : ℕ) : ℝ))
    (α ρ : ℝ) (hα : Irrational α) (_hα0 : 0 < α) (_hα1 : α < 1)
    (d₀ d₁ : ℤ) (_hd : d₀ ≠ d₁) (N₀ : ℕ) (upper : Bool) :
    ¬ ∀ n : ℕ, w (N₀ + n) = mechanicalDigit upper α ρ d₀ d₁ n :=
  not_eventually_sturmian_of_equal_block_separation w hsep α ρ hα _hα0 _hα1 d₀ d₁ _hd N₀ upper

example (b : ℕ) (hb : 2 ≤ b)
    (α ρ : ℝ) (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    (d₀ d₁ : ℤ) (hd : d₀ ≠ d₁) (N₀ : ℕ) (upper : Bool) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ¬ ∀ n : ℕ, ⌊(b : ℝ) ^ (N₀ + n + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ (N₀ + n) * x⌋ =
      mechanicalDigit upper α ρ d₀ d₁ n :=
  omega_not_eventually_sturmian b hb α ρ hα hα0 hα1 d₀ d₁ hd N₀ upper

example (b : ℕ) (hb : 2 ≤ b)
    (α ρ : ℝ) (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    (d₀ d₁ : ℤ) (hd : d₀ ≠ d₁) (N₀ : ℕ) (upper : Bool) :
    let x := (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹
    ¬ ∀ n : ℕ, ⌊(b : ℝ) ^ (N₀ + n + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ (N₀ + n) * x⌋ =
      mechanicalDigit upper α ρ d₀ d₁ n :=
  omega_inv_not_eventually_sturmian b hb α ρ hα hα0 hα1 d₀ d₁ hd N₀ upper


-- At an integral endpoint, the two rounding conventions can give different symbols.
example : mechanicalDigit false (1 / 2) 0 7 8 0 = 7 ∧
    mechanicalDigit true (1 / 2) 0 7 8 0 = 8 := by
  norm_num [mechanicalDigit]

example (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖) :
    ∀ (δ ν : ℝ), 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℝ, 2 ≤ Q ∧ ∀ (p q c : GaussianInt) (n : ℕ), Q ≤ ‖(q : ℂ)‖ →
        q = c * base ^ n → ‖(c : ℂ)‖ ≤ ‖(q : ℂ)‖ ^ δ →
        ‖(q : ℂ)‖ ^ (-ν) < ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
          (p : ℂ) / (q : ℂ)‖ :=
  omega_gaussian_partly_base base hb

example (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : GaussianInt,
      ‖(base : ℂ)‖ ^ (-(1 + ε) * (n : ℝ)) <
        ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
          (p : ℂ) / ((base : ℂ) ^ n)‖ :=
  omega_gaussian_pure_base base hb ε hε

example (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : GaussianInt,
      (5 : ℝ) ^ (-(1 + ε) * (n : ℝ) / 2) <
        ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
          (p : ℂ) / ((2 + Complex.I) ^ n)‖ :=
  omega_gaussian_base_2_add_I ε hε

section

open LemniscateDyadic.GaussianProof Polynomial

private noncomputable def splitPrimeCleared : Matrix (Fin 3) (Fin 3) GaussianInt :=
  fun r s => clearedEntry
    (⟨1, fun _ : Fin 1 => X, fun _ => 1, fun _ => 2⟩ : ClearingData 1)
    (fun _ => (![1, 2, 3] : Fin 3 → GaussianInt) r) (fun _ => gaussianTwoAddI)
    ((![0, 0, 1] : Fin 3 → ℕ) r) 0 0 (fun _ => 0) (fun _ => s.val)

example : splitPrimeCleared.det = 3 * gaussianTwoAddI ∧
    gaussianTwoAddI ∣ splitPrimeCleared.det ∧ ¬ gaussianTwoSubI ∣ splitPrimeCleared.det := by
  have hsquare (a b : GaussianInt) :
      (C a + C b * X) ^ 2 = C (a ^ 2) + C (2 * a * b) * X + C (b ^ 2) * X ^ 2 := by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have hsquareCoeff (a b : GaussianInt) (k : ℕ) :
      ((C a + C b * X) ^ 2).coeff k = (if k = 0 then a ^ 2 else 0) +
        (if k = 1 then 2 * a * b else 0) + (if k = 2 then b ^ 2 else 0) := by
    rw [hsquare]
    simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  have h : splitPrimeCleared = !![1, 1, 1; 1, 2, 4; 0, gaussianTwoAddI, 6 * gaussianTwoAddI] := by
    apply Matrix.ext
    intro r s
    fin_cases r <;> fin_cases s <;>
      simp only [splitPrimeCleared, GaussianProof.clearedEntry, Fin.prod_univ_one, Matrix.of_apply,
        Nat.sub_zero, pow_zero, pow_one, one_mul, Nat.choose_zero_right, Nat.cast_one,
        mul_one, one_pow, map_one, hsquareCoeff, coeff_one, coeff_C, coeff_add, coeff_C_mul_X] <;> decide +kernel
  have hdet : splitPrimeCleared.det = 3 * gaussianTwoAddI := by
    rw [h, Matrix.det_fin_three]
    decide +kernel
  rw [hdet]
  refine ⟨rfl, dvd_mul_left _ _, ?_⟩
  rw [← EuclideanDomain.mod_eq_zero]
  decide +kernel

example : ¬ GaussianPrimeSet {gaussianTwoAddI, (⟨1, -2⟩ : GaussianInt)} := by
  intro h
  apply h.2 gaussianTwoAddI (by simp) ⟨1, -2⟩ (by simp)
    (by decide +kernel)
  exact ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

end

example (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ (p q : GaussianInt), Q ≤ ‖(q : ℂ)‖ → p ≠ 0 → IsCoprime p q →
      ‖(gaussianSmoothPart S p : ℂ)‖ * ‖(gaussianSmoothPart S q : ℂ)‖ * ‖(q : ℂ)‖ ^ (-(2 + ε)) <
        ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) - (p : ℂ) / (q : ℂ)‖ :=
  omega_gaussian_twosided_ridout_reduced S hS ε hε

example (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ (p q : GaussianInt), Q ≤ ‖(q : ℂ)‖ → p ≠ 0 →
      ‖(gaussianSmoothPart S p : ℂ)‖ * ‖(gaussianSmoothPart S q : ℂ)‖ * ‖(q : ℂ)‖ ^ (-(2 + ε)) <
        ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) - (p : ℂ) / (q : ℂ)‖ :=
  omega_gaussian_twosided_ridout_nonzero S hS ε hε

example (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ (p q : GaussianInt), Q ≤ ‖(q : ℂ)‖ → p ≠ 0 →
      GaussianSupported S p → GaussianSupported S q →
      ‖(q : ℂ)‖ ^ (-ε) <
        ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) - (p : ℂ) / (q : ℂ)‖ :=
  omega_gaussian_S_unit_ridout S hS ε hε

example (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖) :
    sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : GaussianInt,
      ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
        (p : ℂ) / (base : ℂ) ^ n‖ < ‖(base : ℂ)‖ ^ (-(n : ℝ) * ν)} = (1 : ℝ) :=
  omega_gaussian_base_irrationality_exponent base hb

example (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℤ,
      ‖(base : ℂ)‖ ^ (-ε * (n : ℝ)) <
        max |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) * ((base ^ n).re : ℝ) - (a : ℝ)|
          |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) * ((base ^ n).im : ℝ) - (b : ℝ)| :=
  omega_lucas_pair_nonapprox base hb ε hε

example (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℤ,
      (5 : ℝ) ^ (-ε * (n : ℝ) / 2) <
        max |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) * ((gaussianTwoAddI ^ n).re : ℝ) - (a : ℝ)|
          |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) * ((gaussianTwoAddI ^ n).im : ℝ) - (b : ℝ)| :=
  omega_lucas_pair_2_add_I_nonapprox ε hε

example (r s : GaussianInt) (hr : r ≠ 0) (hs : s ≠ 0)
    (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ p q : GaussianInt, Q ≤ ‖(q : ℂ)‖ → p ≠ 0 →
      ‖(gaussianSmoothPart S p : ℂ)‖ * ‖(gaussianSmoothPart S q : ℂ)‖ * ‖(q : ℂ)‖ ^ (-(2 + ε)) <
        ‖((r : ℂ) / (s : ℂ)) *
          ((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) - (p : ℂ) / (q : ℂ)‖ :=
  omega_gaussian_multiple_twosided_ridout r s hr hs S hS ε hε

example (r s : GaussianInt) (hr : r ≠ 0) (hs : s ≠ 0)
    (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ p q : GaussianInt, Q ≤ ‖(q : ℂ)‖ → p ≠ 0 →
      GaussianSupported S p → GaussianSupported S q → ‖(q : ℂ)‖ ^ (-ε) <
        ‖((r : ℂ) / (s : ℂ)) *
          ((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) - (p : ℂ) / (q : ℂ)‖ :=
  omega_gaussian_multiple_S_unit_ridout r s hr hs S hS ε hε

example (r s : GaussianInt) (hr : r ≠ 0) (hs : s ≠ 0)
    (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : GaussianInt,
      ‖(base : ℂ)‖ ^ (-(1 + ε) * (n : ℝ)) <
        ‖((r : ℂ) / (s : ℂ)) *
          ((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
          (p : ℂ) / (base : ℂ) ^ n‖ :=
  omega_gaussian_multiple_pure_base r s hr hs base hb ε hε

example (r s : GaussianInt) (hr : r ≠ 0) (hs : s ≠ 0)
    (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖) :
    sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : GaussianInt,
      ‖((r : ℂ) / (s : ℂ)) *
          ((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
        (p : ℂ) / (base : ℂ) ^ n‖ < ‖(base : ℂ)‖ ^ (-(n : ℝ) * ν)} = (1 : ℝ) :=
  omega_gaussian_multiple_base_exponent r s hr hs base hb

section QuadraticControls

open LemniscateDyadic.Quadratic

example : Irrational (quotientValue (⟨1, 1⟩ : IntSqrtTwo) 1) := by
  simpa [quotientValue] using (irrational_intCast_add_iff (m := 1)).2 irrational_sqrt_two

example : conjugateValue (⟨1, 1⟩ : IntSqrtTwo) 1 = 1 - Real.sqrt 2 ∧
    conjugateValue (⟨1, 1⟩ : IntSqrtTwo) 1 ≠ 0 := by
  have hs : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  constructor
  · norm_num [conjugateValue]
  · rw [show conjugateValue (⟨1, 1⟩ : IntSqrtTwo) 1 = 1 - Real.sqrt 2 by
      norm_num [conjugateValue]]
    linarith

example : tripleHeight 1 1 1 = 1 + Real.sqrt 2 := by
  change relativeHeight (⟨1, 1⟩ : IntSqrtTwo) 1 = _
  rw [relativeHeight_of_coprime (isCoprime_one_right)]
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h₁ : 1 ≤ |1 + Real.sqrt 2| := by
    rw [abs_of_nonneg (by positivity)]
    linarith [Real.sqrt_nonneg 2]
  have h₂ : |1 - Real.sqrt 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg 2]
  norm_num [coordinateHeight, max_eq_left h₁, max_eq_right h₂,
    abs_of_nonneg (by positivity : 0 ≤ 1 + Real.sqrt 2)]

example :
    Irrational (quotientValue (⟨3, 1⟩ : IntSqrtTwo) ⟨1, 1⟩) ∧
    relativeHeight (⟨3, 1⟩ : IntSqrtTwo) ⟨1, 1⟩ = 7 := by
  let s := Real.sqrt 2
  have hsq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 1 < s := by nlinarith [Real.sqrt_nonneg 2]
  have hs' : s < 2 := by nlinarith [Real.sqrt_nonneg 2]
  constructor
  · have he : quotientValue (⟨3, 1⟩ : IntSqrtTwo) ⟨1, 1⟩ = (-1 : ℤ) + (2 : ℤ) * s := by
      simp only [quotientValue, realEmbedding_apply]
      push_cast
      change (3 + 1 * s) / (1 + 1 * s) = -1 + 2 * s
      field_simp
      nlinarith
    rw [he]
    exact (irrational_intCast_add_iff (m := -1)).2
      ((irrational_intCast_mul_iff (m := 2)).2 ⟨by norm_num, irrational_sqrt_two⟩)
  · have hc : IsCoprime (⟨3, 1⟩ : IntSqrtTwo) ⟨1, 1⟩ := by
      refine ⟨0, ⟨-1, 1⟩, ?_⟩
      decide
    rw [relativeHeight_of_coprime hc]
    norm_num only [coordinateHeight, realEmbedding_apply, realConjugate_apply,
      Int.cast_ofNat, Int.cast_one, one_mul]
    change max |(3 : ℝ) + s| |1 + s| * max |3 - s| |1 - s| = 7
    rw [abs_of_pos (by linarith : 0 < 3 + s), abs_of_pos (by linarith : 0 < 1 + s),
      abs_of_pos (by linarith : 0 < 3 - s), abs_of_neg (by linarith : 1 - s < 0),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith

example :
    let z : GaussianSqrtTwo := ⟨⟨1, 1⟩, 1⟩
    complexConjugate z ≠ 0 ∧ 1 ≤ ‖complexEmbedding z‖ * ‖complexConjugate z‖ := by
  let z : GaussianSqrtTwo := ⟨⟨1, 1⟩, 1⟩
  have hz : z ≠ 0 := by
    intro h
    have he := congrArg (fun w : GaussianSqrtTwo => w.im.re) h
    norm_num [z] at he
  exact ⟨fun h => hz (complexConjugate_injective (h.trans (map_zero complexConjugate).symm)),
    one_le_norm_mul_conjugate hz⟩

example : tripleHeight 3 0 2 = 9 := by
  have hc : IsCoprime (3 : ℤ) 2 := ⟨-1, 2, by norm_num⟩
  rw [tripleHeight_rational 3 2 hc]
  norm_num

end QuadraticControls

section

open SiegelLandau SeparatedWeightPA PAWeightGeometry LemniscateInterpolationMatrix

example (b : ℕ) (hb : 2 ≤ b)
    (δ ν : ℚ) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hν : 1 + δ < ν) :
    let ε := ν - 1 - δ
    let hε : 0 < ε := by dsimp only [ε]; linarith
    ¬ ∃ (p : Fin (tupleLength ε) → ℤ) (q c n : Fin (tupleLength ε) → ℕ),
      Function.Injective (fun i => (p i : ℝ) / (q i : ℝ)) ∧
      AboveThresholds (successiveThresholds (tupleLength ε) (separationParameter hε))
        (rationalLogWeights q) ∧
      (∀ i, 2 ≤ q i ∧ (minWeight ε : ℝ) ≤ Real.log (q i : ℝ)) ∧
      (∀ i, 1 ≤ c i ∧ q i = c i * b ^ n i ∧ (c i : ℝ) ≤ (q i : ℝ) ^ (δ : ℝ)) ∧
      (∀ i, |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p i : ℝ) / (q i : ℝ)| ≤
        (q i : ℝ) ^ (-(ν : ℝ))) :=
  omega_siegel_landau_partly_base_explicit b hb δ ν hδ hδ₁ hν

example :
    ¬ ∃ (p : Fin 14411518807585587200002 → ℤ) (n : Fin 14411518807585587200002 → ℕ),
      Function.Injective (fun i => (p i : ℝ) / ((2 : ℕ) ^ n i : ℕ)) ∧
      AboveThresholds
        (successiveThresholds 14411518807585587200002
          (separationPower 3323069989462289682263898752418367458508801344))
        (rationalLogWeights (fun i => 2 ^ n i)) ∧
      (∀ i, (2 : ℕ) ^ 3777893186295716170957848578 ≤ 2 ^ n i) ∧
      (∀ i, |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t^4)) -
        (p i : ℝ) / ((2 : ℕ)^n i : ℕ)| ≤ (((2 : ℕ)^n i : ℕ) : ℝ)^(-(2 : ℝ))) :=
  omega_siegel_landau_dyadic_benchmark

example (S : Finset ℕ) (ε : ℚ) (hε : 0 < ε) :
    ¬ ∃ (p : Fin (profileTupleLength S ε) → ℤ) (q : Fin (profileTupleLength S ε) → ℕ),
      Function.Injective (fun i => (p i : ℝ)/(q i : ℝ)) ∧
      AboveThresholds (successiveThresholds (profileTupleLength S ε)
        (separationParameter (profileStep_pos hε))) (rationalLogWeights q) ∧
      (∀ i, 2 ≤ q i ∧ (profileMinWeight ε : ℝ) ≤ Real.log (q i : ℝ) ∧
        p i ≠ 0 ∧ Nat.Coprime (p i).natAbs (q i)) ∧
      (∀ i, |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t^4)) - (p i : ℝ)/(q i : ℝ)| ≤
        ((∏ r ∈ S, r ^ (p i).natAbs.factorization r : ℕ) : ℝ) *
          ((∏ r ∈ S, r ^ (q i).factorization r : ℕ) : ℝ) * (q i : ℝ)^(-(2+(ε : ℝ)))) :=
  omega_siegel_landau_twosided_finite_S_explicit S ε hε


example (n : ℕ) : separationPower n = 2 ^ n :=
  separationPower_eq n

example : tupleLength (1 : ℚ) = 14411518807585587200002 ∧
    minWeight (1 : ℚ) = 1888946593147858085478924289 := by
  decide +kernel

example :
    (2 * tupleLength (1 : ℚ) + 20) * (8 * tupleLength (1 : ℚ) + 40) =
      3323069989462289682263898752418367458508801344 ∧
    2 * minWeight (1 : ℚ) = 3777893186295716170957848578 := by
  decide +kernel

example :
    4 * (1 / 128 : ℚ)^2 <
      3 * ((127 / 128) * (1 - (1 / 128)^2) - 2017 / 2048) - (1 - 2017 / 2048) := by
  norm_num

end
