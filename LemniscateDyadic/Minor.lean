import LemniscateDyadic.Entry
import LemniscateDyadic.Labels
import LemniscateDyadic.Determinant

noncomputable section

namespace LemniscateDyadic

open QuadraticPi OAI.PiExponent
open LemniscateArithmetic LemniscateDeterminant MatrixArithmetic
open scoped BigOperators

private theorem column_ext {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    {u v : LemniscateDeterminant.Column w0 w H}
    (ha : xDegree u = xDegree v) (hb : yDegree u = yDegree v)
    (hτ : ∀ i, additiveDegree u i = additiveDegree v i) : u = v := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact Fin.cases ha (Fin.cases hb hτ) i

private def lowerColumn {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (u : LemniscateDeterminant.Column w0 w H)
    (τ : Fin m → ℕ) (hτ : ∀ i, τ i ≤ additiveDegree u i) :
    LemniscateDeterminant.Column w0 w H := by
  let a : Fin (m + 1 + 1) → ℕ := Fin.cases (xDegree u) (Fin.cases (yDegree u) τ)
  refine ⟨⟨a, ?_⟩, yDegree_le_one u⟩
  apply (InterpolationMatrix.column_mem_iff (by positivity : 0 < 2 * w0)
    (Fin.cases (by positivity : 0 < 3 * w0) hw) a).2
  have hs := source_weight_le hw0 hw u
  have hsum : ∑ i, w i * (τ i : ℝ) ≤ ∑ i, w i * (additiveDegree u i : ℝ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hτ i) (hw i).le
  simp only [a, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
  linarith

private abbrev RowIndex {m : ℕ} (N : ℕ) (v0 theta H : ℝ) (q : Fin m → ℕ) :=
  LemniscateDeterminant.Row N v0 theta (logWeights q) H

private abbrev LabelIndex {m : ℕ} (N : ℕ) (w0 H : ℝ) (q : Fin m → ℕ) :=
  Label N w0 (logWeights q) H

private def coeffRow {m N : ℕ} {w0 v0 theta H : ℝ} {q : Fin m → ℕ}
    (d : ClearedData m) (c : Fin m → ℕ) (r : RowIndex N v0 theta H q)
    (t : LabelIndex N w0 H q) : Gaussian :=
  if t.1 = r.1 then
    rowCoeff d c (r.2.1 0) (xDegree t.2) (yDegree t.2)
      (fun i => r.2.1 i.succ) (additiveDegree t.2)
  else 0

private def coeffColumn {m N : ℕ} {w0 H : ℝ} {q : Fin m → ℕ}
    (d : ClearedData m) (p : Fin m → ℤ) (t : LabelIndex N w0 H q)
    (u : LemniscateDeterminant.Column w0 (logWeights q) H) : Gaussian :=
  if xDegree t.2 = xDegree u ∧ yDegree t.2 = yDegree u ∧
      (∀ i, additiveDegree t.2 i ≤ additiveDegree u i) then
    columnCoeff d (fun i => (⟨gaussianCenter N t.1, gaussianCenter_mem N t.1⟩ : Gaussian) *
      (p i : Gaussian)) (additiveDegree t.2) (additiveDegree u)
  else 0

private theorem sum_labels_eq {m N : ℕ} {w0 v0 theta H : ℝ}
    {q : Fin m → ℕ} (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (r : RowIndex N v0 theta H q)
    (u : LemniscateDeterminant.Column w0 (logWeights q) H)
    (d : ClearedData m) (p : Fin m → ℤ) (base : ℕ) (c n : Fin m → ℕ) :
    (∑ t : LabelIndex N w0 H q,
      ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2) *
        coeffRow d c r t) * coeffColumn d p t u) =
      ∑ τ : (∀ i, Fin (additiveDegree u i + 1)),
        ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) (fun i => τ i) *
          rowCoeff d c (r.2.1 0) (xDegree u) (yDegree u) (fun i => r.2.1 i.succ)
            (fun i => τ i)) *
        columnCoeff d (fun i => (⟨gaussianCenter N r.1, gaussianCenter_mem N r.1⟩ : Gaussian) *
          (p i : Gaussian)) (fun i => τ i) (additiveDegree u) := by
  classical
  let good (t : LabelIndex N w0 H q) : Prop :=
    t.1 = r.1 ∧ xDegree t.2 = xDegree u ∧ yDegree t.2 = yDegree u ∧
      (∀ i, additiveDegree t.2 i ≤ additiveDegree u i)
  let f (τ : ∀ i, Fin (additiveDegree u i + 1)) : LabelIndex N w0 H q :=
    (r.1, lowerColumn hw0 (fun i => ceil_log_weight_pos (hq i)) u
      (fun i => τ i) (fun i => Nat.le_of_lt_succ (τ i).isLt))
  have hf (τ : ∀ i, Fin (additiveDegree u i + 1)) : good (f τ) :=
    ⟨rfl, rfl, rfl, fun i => Nat.le_of_lt_succ (τ i).isLt⟩
  have hrestrict :
      (∑ t ∈ Finset.univ.filter good,
        ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2) *
          coeffRow d c r t) * coeffColumn d p t u) =
      ∑ t : LabelIndex N w0 H q,
        ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2) *
          coeffRow d c r t) * coeffColumn d p t u := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t _ ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good] at ht
    by_cases hg : t.1 = r.1
    · have hz : ¬ (xDegree t.2 = xDegree u ∧ yDegree t.2 = yDegree u ∧
          (∀ i, additiveDegree t.2 i ≤ additiveDegree u i)) := fun h => ht ⟨hg, h⟩
      simp [coeffColumn, ite_eq_right hz]
    · simp [coeffRow, hg]
  rw [← hrestrict]
  symm
  apply Finset.sum_bij (fun τ _ => f τ)
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf τ⟩
  · intro τ _ σ _ h
    funext i
    have hi := congrArg (fun t : LabelIndex N w0 H q => additiveDegree t.2 i) h
    exact Fin.ext hi
  · intro t ht
    have hg := (Finset.mem_filter.mp ht).2
    refine ⟨fun i => ⟨additiveDegree t.2 i, Nat.lt_succ_of_le (hg.2.2.2 i)⟩,
      Finset.mem_univ _, ?_⟩
    exact Prod.ext hg.1.symm (column_ext hg.2.1.symm hg.2.2.1.symm (fun _ => rfl))
  · intro τ _
    simp only [coeffRow, coeffColumn, ite_eq_left (hf τ).1, ite_eq_left (hf τ).2]
    rfl

open Matrix in
/-- A lower bound on the total exponent of each supported injective label assignment
gives the same power of the integer base in the cleared Gaussian determinant. -/
theorem selected_minor_power {m N S : ℕ} {w0 v0 theta F H : ℝ}
    (base : ℕ) (p : Fin m → ℤ) (q c n : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hqn : ∀ i, q i = c i * base ^ n i) (hw0 : 0 < w0)
    (selection : RowIndex N v0 theta H q → LemniscateDeterminant.Column w0 (logWeights q) H)
    (L : ℕ)
    (hL : ∀ g : RowIndex N v0 theta H q → LabelIndex N w0 H q,
      Function.Injective g →
      (∀ r i, r.2.1 i.succ ≤ additiveDegree (g r).2 i) →
      L ≤ ∑ r, exponent n (fun i => r.2.1 i.succ) (additiveDegree (g r).2)) :
    ∃ z ∈ quadraticOrder 1,
      (∏ r : RowIndex N v0 theta H q,
        (denominator q (truncationOrders q F v0) H *
          rowScale q (fun i => r.2.1 i.succ) : ℝ)) *
        (∏ r : RowIndex N v0 theta H q, columnScale q (additiveDegree (selection r))) *
        (LemniscateDeterminant.selectedMinor N S w0 v0 theta F H p q selection).det = (base : ℂ) ^ L * z := by
  classical
  let φ : Gaussian →+* ℂ := (quadraticOrder 1).subtype
  let T := localLogOrders q F v0
  let L₀ (i : Fin m) := Nat.lcmUpto (T i - 1)
  obtain ⟨x, hx⟩ := baseTrunc_mem φ S
  let ell (i : Fin m) := (cleared_logTrunc_mem φ (T i)).choose
  have hℓ (i : Fin m) : (ell i).map φ = Polynomial.C (L₀ i : ℂ) * logTrunc (T i) :=
    (cleared_logTrunc_mem φ (T i)).choose_spec
  let d : ClearedData m := ⟨x, ell, L₀, fun i => ⌊H / logWeights q i⌋₊, q⟩
  let e (r : RowIndex N v0 theta H q) (t : LabelIndex N w0 H q) :=
    exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2)
  let A : Matrix (RowIndex N v0 theta H q) (RowIndex N v0 theta H q) Gaussian :=
    fun r => ∑ t, ((base : Gaussian) ^ e r t * coeffRow d c r t) •
      (fun s => coeffColumn d p t (selection s))
  have hdiv : (base : Gaussian) ^ L ∣ A.det := by
    apply supported_power_dvd_det (base : Gaussian) L e (coeffRow d c)
      (fun t s => coeffColumn d p t (selection s))
    intro g hg hsup
    apply hL g hg
    intro r i
    by_contra! hi
    apply hsup r
    unfold coeffRow
    split
    · exact rowCoeff_eq_zero _ _ _ _ _ _ _ (fun hh => (not_le_of_gt hi) (hh i))
    · rfl
  have hentry (r s : RowIndex N v0 theta H q) :
      φ (A r s) =
        ((denominator q (truncationOrders q F v0) H * rowScale q (fun i => r.2.1 i.succ) : ℝ) : ℂ) *
          ((columnScale q (additiveDegree (selection s)) : ℝ) *
            LemniscateDeterminant.selectedMinor N S w0 v0 theta F H p q selection r s) := by
    simp only [A, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_labels_eq hq hw0]
    have hh := cleared_entry_expansion S T
      (⟨gaussianCenter N r.1, gaussianCenter_mem N r.1⟩ : Gaussian) p d base c n hqn
      (fun i => show q i ≠ 0 from by have := hq i; omega) hx hℓ (r.2.1 0) (xDegree (selection s))
      (yDegree (selection s)) (fun i => r.2.1 i.succ) (additiveDegree (selection s))
      (column_coordinate_le_floor hw0 (fun i => ceil_log_weight_pos (hq i)) (selection s))
    rw [← hh]
    have hcenter : gaussianCast ⟨gaussianCenter N r.1, gaussianCenter_mem N r.1⟩ =
        gaussianCenter N r.1 := rfl
    simp only [hcenter, d, L₀, T, localLogOrders, Nat.add_sub_cancel, denominator, rowScale,
      columnScale, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_prod,
      Complex.ofReal_pow, Complex.ofReal_natCast, LemniscateDeterminant.selectedMinor,
      LemniscateDeterminant.matrix,
      Matrix.submatrix_apply, id_eq, div_eq_mul_inv]
    ring
  obtain ⟨z, hz⟩ := hdiv
  refine ⟨φ z, z.property, ?_⟩
  have hm := congrArg φ hz
  simp only [map_mul, map_pow, map_natCast] at hm
  rw [φ.map_det] at hm
  change (A.map φ).det = _ at hm
  rw [show A.map φ = _ from Matrix.ext hentry, det_row_column_scale] at hm
  simpa only [Complex.ofReal_prod] using hm

end LemniscateDyadic
