import LemniscateDyadic.Minor

noncomputable section

namespace LemniscateDyadic

open QuadraticPi OAI.PiExponent
open LemniscateDeterminant MatrixArithmetic
open scoped BigOperators

private theorem base_log_lower (base : ℕ) (hb : 2 ≤ base) (δ : ℝ) (hδ : δ ≤ 1) (q c n : ℕ)
    (hc : 1 ≤ c) (hqn : q = c * base ^ n) (hco : (c : ℝ) ≤ (q : ℝ) ^ δ) :
    (1 - δ) * (logWeights (fun _ : Fin 1 => q) 0 - 1) ≤ (n : ℝ) * Real.log (base : ℝ) := by
  have hcR : 0 < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hbR : 0 < (base : ℝ) := by exact_mod_cast (by omega : 0 < base)
  have hqR : 0 < (q : ℝ) := by
    rw [hqn, Nat.cast_mul, Nat.cast_pow]
    exact mul_pos hcR (pow_pos hbR _)
  have hlog := Real.log_le_log hcR hco
  rw [Real.log_rpow hqR] at hlog
  have he : Real.log (q : ℝ) = Real.log (c : ℝ) + (n : ℝ) * Real.log (base : ℝ) := by
    rw [hqn, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul hcR.ne' (pow_pos hbR _).ne', Real.log_pow]
  have hw : logWeights (fun _ : Fin 1 => q) 0 - 1 ≤ Real.log (q : ℝ) := by
    have := (Nat.ceil_lt_add_one (Real.log_natCast_nonneg q)).le
    unfold logWeights
    linarith
  exact (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hδ)).trans (by linarith)

private theorem sum_exponent_lower {m : ℕ} {w : Fin m → ℝ} {H wmin U : ℝ}
    (base : ℕ) (n β τ : Fin m → ℕ) (hβτ : ∀ i, β i ≤ τ i)
    (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ w i) (hU : 0 ≤ U)
    (hτ : weight w τ ≤ H) (hn : ∀ i, U * (w i - 1) ≤ (n i : ℝ) * Real.log (base : ℝ)) :
    U * (weight w τ - weight w β) - U * H / wmin ≤
      (exponent n β τ : ℝ) * Real.log (base : ℝ) := by
  have hone : (∑ i, ((τ i - β i : ℕ) : ℝ)) ≤ H / wmin := by
    apply (le_div_iff₀ hmin).2
    rw [mul_comm, Finset.mul_sum]
    apply le_trans _ hτ
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (τ i) (β i)) hmin.le).trans
      (mul_le_mul_of_nonneg_right (hwmin i) (Nat.cast_nonneg _))
  calc
    _ ≤ U * (weight w τ - weight w β) - U * ∑ i, ((τ i - β i : ℕ) : ℝ) := by
      rw [mul_div_assoc]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hone hU) _
    _ = ∑ i, U * (w i - 1) * ((τ i - β i : ℕ) : ℝ) := by
      simp only [weight, ← Finset.sum_sub_distrib, Finset.mul_sum, Nat.cast_sub (hβτ _)]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, (n i : ℝ) * Real.log (base : ℝ) * ((τ i - β i : ℕ) : ℝ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hn i) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [exponent, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem selected_minor_base_lower {m N S : ℕ} {w0 v0 theta F H wmin δ A η : ℝ}
    (base : ℕ) (hb : 2 ≤ base) (p : Fin m → ℤ) (q c n : Fin m → ℕ)
    (hq : ∀ i, 2 ≤ q i) (hc : ∀ i, 1 ≤ c i)
    (hqn : ∀ i, q i = c i * base ^ n i) (hco : ∀ i, (c i : ℝ) ≤ (q i : ℝ) ^ δ)
    (hδ : δ ≤ 1) (hN : 0 < N) (hw0 : 0 < w0) (hv0 : 0 < v0)
    (htheta : 0 < theta) (hF : 0 ≤ F) (hH : 0 < H) (hA : 0 ≤ A)
    (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ logWeights q i)
    (hcard : (Fintype.card {t : Label N w0 (logWeights q) H //
        weight (logWeights q) (additiveDegree t.2) ≤ A * H} : ℝ) ≤
      η * (Fintype.card (LemniscateDeterminant.Row N v0 theta (logWeights q) H) : ℝ))
    (selection : LemniscateDeterminant.Row N v0 theta (logWeights q) H →
      LemniscateDeterminant.Column w0 (logWeights q) H)
    (hdet : (selectedMinor N S w0 v0 theta F H p q selection).det ≠ 0) :
    -1 + (1 - δ) * (A * (1 - η)) + δ * meanRowWeight (N ^ 2) v0 theta q H -
      (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + (theta + (1 - δ)) / wmin) ≤
      Real.log ‖(selectedMinor N S w0 v0 theta F H p q selection).det‖ /
        ((Fintype.card (LemniscateDeterminant.Row N v0 theta (logWeights q) H) : ℝ) * H) := by
  classical
  let R := LemniscateDeterminant.Row N v0 theta (logWeights q) H
  let J := Label N w0 (logWeights q) H
  let M : ℝ := Fintype.card R
  let U := 1 - δ
  let μ := meanRowWeight (N ^ 2) v0 theta q H
  let W := weight (logWeights q)
  let D := denominator q (truncationOrders q F v0) H
  let mat := selectedMinor N S w0 v0 theta F H p q selection
  let B := M * H * (U * (A * (1 - η) - μ) - U / wmin)
  let L : ℕ := ⌈B / Real.log (base : ℝ)⌉₊
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hq0 : ∀ i, 0 < q i := fun i => by have := hq i; omega
  have hbR : 1 < (base : ℝ) := by exact_mod_cast (by omega : 1 < base)
  have hlogBase : 0 < Real.log (base : ℝ) := Real.log_pos hbR
  have hU : 0 ≤ U := sub_nonneg.mpr hδ
  have hM : 0 < M := by
    change 0 < (Fintype.card R : ℝ)
    exact_mod_cast actual_row_card_pos (pow_pos hN 2) hv0 htheta hH hw
  have hMH := mul_pos hM hH
  have hWb : (∑ r : R, W (fun i => r.2.1 i.succ)) = M * H * μ := by
    simp only [μ, meanRowWeight, rowWeightedSum, M, R, W, weight, mul_div_cancel₀ _ hMH.ne']
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hL : ∀ g : R → J, Function.Injective g →
      (∀ r i, r.2.1 i.succ ≤ additiveDegree (g r).2 i) →
      L ≤ ∑ r, exponent n (fun i => r.2.1 i.succ) (additiveDegree (g r).2) := by
    intro g hg hsup
    have hsum := assignment_weight_lower g hg (fun t => W (additiveDegree t.2))
      (fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
      (mul_nonneg hA hH.le) hcard
    have hrow (r : R) : U * (W (additiveDegree (g r).2) -
        W (fun i => r.2.1 i.succ)) - U * H / wmin ≤
        (exponent n (fun i => r.2.1 i.succ) (additiveDegree (g r).2) : ℝ) * Real.log (base : ℝ) := by
      apply sum_exponent_lower base n _ _ (hsup r) hmin hwmin hU
      · have hs := source_weight_le hw0 hw (g r).2
        exact (le_add_of_nonneg_left (by positivity)).trans hs
      · intro i
        exact base_log_lower base hb δ hδ (q i) (c i) (n i) (hc i) (hqn i) (hco i)
    have hh := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hrow r)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hWb] at hh
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hlogBase).2
    push_cast
    change (1 - η) * M * (A * H) ≤ ∑ r : R, W (additiveDegree (g r).2) at hsum
    change U * ((∑ r : R, W (additiveDegree (g r).2)) - M * H * μ) -
      M * (U * H / wmin) ≤ _ at hh
    calc
      B = U * ((1 - η) * M * (A * H) - M * H * μ) - M * (U * H / wmin) := by
        dsimp only [B]
        ring
      _ ≤ _ := (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hsum _) hU) _).trans hh
  obtain ⟨z, hz, hzEq⟩ := selected_minor_power (S := S) (F := F) base p q c n hq hqn hw0 selection L hL
  have hD := denominator_pos q (truncationOrders q F v0) H
  let r (i : R) : ℝ := D * rowScale q (fun j => i.2.1 j.succ)
  let s (i : R) : ℝ := columnScale q (additiveDegree (selection i))
  have hr (i : R) : 0 < r i := mul_pos hD (rowScale_pos hq0 _)
  have hs (i : R) : 0 < s i := columnScale_pos hq0 _
  have hrp : 0 < ∏ i : R, r i := Finset.prod_pos (fun i _ => hr i)
  have hsp : 0 < ∏ i : R, s i := Finset.prod_pos (fun i _ => hs i)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hzEq
    have hrC : (((∏ i : R, r i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
    have hsC : (((∏ i : R, s i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
    exact (mul_ne_zero (mul_ne_zero hrC hsC) hdet) hzEq
  have hn := Real.log_nonneg (one_le_norm_of_mem_quadraticOrder 1 hz hz0)
  have he := congrArg (fun z : ℂ => Real.log ‖z‖) hzEq
  change Real.log ‖(((∏ i : R, r i) : ℝ) : ℂ) * (((∏ i : R, s i) : ℝ) : ℂ) * mat.det‖ =
    Real.log ‖(base : ℂ) ^ L * z‖ at he
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp,
    abs_of_pos hsp, Complex.norm_natCast] at he
  rw [Real.log_mul (mul_pos hrp hsp).ne' (norm_pos_iff.mpr hdet).ne',
    Real.log_mul hrp.ne' hsp.ne',
    Real.log_mul (pow_pos (zero_lt_one.trans hbR) L).ne' (norm_pos_iff.mpr hz0).ne',
    Real.log_pow, Real.log_prod (fun i _ => (hr i).ne'), Real.log_prod (fun i _ => (hs i).ne')] at he
  have hrlog (i : R) : Real.log (r i) =
      Real.log D - ∑ j, (i.2.1 j.succ : ℝ) * Real.log (q j : ℝ) := by
    dsimp only [r]
    rw [Real.log_mul hD.ne' (rowScale_pos hq0 _).ne', log_rowScale hq0, sub_eq_add_neg]
  simp only [hrlog, s, log_columnScale hq0, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at he
  change M * Real.log D - rowCost (N ^ 2) v0 theta q H + columnCost q selection +
    Real.log ‖mat.det‖ = (L : ℝ) * Real.log (base : ℝ) + Real.log ‖z‖ at he
  have hDlog := mul_le_mul_of_nonneg_left (log_denominator_le F v0 H hF hv0 hH hw) hM.le
  have hcols := selected_column_log_cost_le q hq hw0 selection
  have hrows := all_row_log_cost_lower (K := N ^ 2) (H := H) q hq hv0 htheta hmin hwmin
  have hrows' : M * H * μ - M * H * theta / wmin ≤ rowCost (N ^ 2) v0 theta q H := by
    unfold μ meanRowWeight
    rw [mul_div_cancel₀ _ hMH.ne']
    exact hrows
  have hceil : B ≤ (L : ℝ) * Real.log (base : ℝ) :=
    (div_le_iff₀ hlogBase).mp (Nat.le_ceil (B / Real.log (base : ℝ)))
  change M * Real.log D ≤ _ at hDlog
  change _ ≤ M * H at hcols
  apply (le_div_iff₀ hMH).2
  change (-1 + U * (A * (1 - η)) + δ * μ -
    (Arithmetic.lcmConstant * F * (m : ℝ) / v0 +
      Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + (theta + U) / wmin)) * (M * H) ≤
        Real.log ‖mat.det‖
  dsimp only [B] at hceil
  have hδU : δ = 1 - U := by dsimp [U]; ring
  rw [hδU]
  calc
    _ = M * H * (U * (A * (1 - η) - μ) - U / wmin) -
        M * (H * (Arithmetic.lcmConstant * F * (m : ℝ) / v0 +
          Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i)) -
        M * H + (M * H * μ - M * H * theta / wmin) := by ring
    _ ≤ (L : ℝ) * Real.log (base : ℝ) - M * Real.log D -
        columnCost q selection + rowCost (N ^ 2) v0 theta q H :=
      add_le_add (sub_le_sub (sub_le_sub hceil hDlog) hcols) hrows'
    _ ≤ Real.log ‖mat.det‖ := by linarith only [he, hn]

end LemniscateDyadic
