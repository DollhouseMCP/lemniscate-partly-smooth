import LemniscateDyadic.Spec
import LemniscateDyadic.FiniteSmooth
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
