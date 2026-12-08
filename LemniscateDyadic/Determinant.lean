-- Adapted from ArctanPartlySmooth/Determinant.lean and MuBLog (Apache-2.0).
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace LemniscateDyadic

open scoped BigOperators

/-- In the row expansion, repeated labels and zero row coefficients contribute
zero. Every remaining term carries the stipulated total power of two. -/
theorem supported_power_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J]
    (L : ℕ) (e : I → J → ℕ) (c : I → J → R) (v : J → I → R)
    (hL : ∀ f : I → J, Function.Injective f → (∀ i, c i (f i) ≠ 0) →
      L ≤ ∑ i, e i (f i)) :
    (2 : R) ^ L ∣ Matrix.det (fun i => ∑ j, ((2 : R) ^ e i j * c i j) • v j) := by
  classical
  let D := (Matrix.detRowAlternating : (I → R) [⋀^I]→ₗ[R] R)
  change (2 : R) ^ L ∣ D.toMultilinearMap (fun i => ∑ j, ((2 : R) ^ e i j * c i j) • v j)
  rw [D.toMultilinearMap.map_sum]
  refine Finset.dvd_sum (fun f _ => ?_)
  change (2 : R) ^ L ∣ D (fun i => ((2 : R) ^ e i (f i) * c i (f i)) • v (f i))
  rw [D.map_smul_univ, smul_eq_mul]
  by_cases hc : ∀ i, c i (f i) ≠ 0
  swap
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    have hz : (∏ j, (2 : R) ^ e j (f j) * c j (f j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hz]
  by_cases hf : Function.Injective f
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (2 : R) (hL f hf hc)) _) _
  · obtain ⟨i, k, hik, hne⟩ := Function.not_injective_iff.mp hf
    have H : D (fun i => v (f i)) = 0 :=
      D.map_eq_zero_of_eq _ (congrArg v hik) hne
    simp [H]

end LemniscateDyadic
