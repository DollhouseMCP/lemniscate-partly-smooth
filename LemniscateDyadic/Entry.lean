import QuadraticPi.LemniscateArithmetic
import QuadraticPi.QuadraticRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

namespace LemniscateDyadic

open QuadraticPi QuadraticPi.LemniscateArithmetic
open scoped BigOperators

private theorem binomial_clearing {R : Type*} [CommRing R]
    (L z G : R) (h α β : ℕ) (hα : α ≤ h) :
    L ^ h * (α.choose β : R) * (z + G) ^ (α - β) =
      ∑ τ : Fin (α + 1), L ^ (h - τ) * (α.choose τ : R) * z ^ (α - τ) *
        (L ^ β * ((τ : ℕ).choose β : R) * (L * G) ^ ((τ : ℕ) - β)) := by
  classical
  by_cases hβ : β ≤ α
  · rw [add_comm z G, add_pow, Finset.mul_sum]
    let f (τ : ℕ) : R := L ^ (h - τ) * (α.choose τ : R) * z ^ (α - τ) *
      (L ^ β * (τ.choose β : R) * (L * G) ^ (τ - β))
    change (∑ k ∈ Finset.range (α - β + 1),
      L ^ h * (α.choose β : R) * (G ^ k * z ^ (α - β - k) * ((α - β).choose k : R))) =
      ∑ τ : Fin (α + 1), f τ
    rw [Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ τ ∈ Finset.Icc β α, f τ := by
        apply Finset.sum_bij (fun k _ => β + k)
        · intro k hk
          simp only [Finset.mem_range] at hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro x _ y _ hxy
          exact Nat.add_left_cancel hxy
        · intro τ hτ
          rw [Finset.mem_Icc] at hτ
          exact ⟨τ - β, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          have hkα := Finset.mem_range.mp hk
          have hchoose := congrArg (fun j : ℕ => (j : R))
            (Nat.choose_mul (n := α) (k := β + k) (s := β) (by omega))
          push_cast at hchoose
          rw [show β + k - β = k by omega] at hchoose
          dsimp only [f]
          have hL : L ^ h = L ^ (h - (β + k)) * L ^ β * L ^ k := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          rw [show α - (β + k) = α - β - k by omega,
            show β + k - β = k by omega, mul_pow, hL]
          linear_combination
            (L ^ (h - (β + k)) * L ^ β * L ^ k * G ^ k * z ^ (α - β - k)) * (-hchoose)
      _ = _ := Finset.sum_subset (fun τ hτ => Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hτ).2
        omega)) (fun τ hτ hnot => by
          have hτα := Finset.mem_range.mp hτ
          have htβ : τ < β := by
            rw [Finset.mem_Icc] at hnot
            omega
          simp [f, Nat.choose_eq_zero_of_lt htβ])
  · have hlt : α < β := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro τ _
    have htβ : (τ : ℕ) < β := by have := τ.isLt; omega
    simp [Nat.choose_eq_zero_of_lt htβ]

private theorem scale_center (q : ℂ) (hq : q ≠ 0) (z : ℂ) (G : Polynomial ℂ) :
    Polynomial.C q * (Polynomial.C (z / q) + G) =
      Polynomial.C z + Polynomial.C q * G := by
  rw [mul_add, ← map_mul, mul_div_cancel₀ _ hq]

abbrev Gaussian := ↥(QuadraticPi.quadraticOrder 1)

structure ClearedData (m : ℕ) (R : Type := Gaussian) [CommRing R] where
  x : Polynomial R
  ell : Fin m → Polynomial R
  L : Fin m → ℕ
  e : Fin m → ℕ
  q : Fin m → ℕ

abbrev gaussianCast : Gaussian →+* ℂ := (quadraticOrder 1).subtype

def rowCoeff {m : ℕ} {R : Type} [CommRing R] (d : ClearedData m R) (c : Fin m → ℕ)
    (k a b : ℕ) (β τ : Fin m → ℕ) : R :=
  (∏ i, (c i : R) ^ (τ i - β i) * (d.L i : R) ^ β i *
    ((τ i).choose (β i) : R)) *
    (d.x ^ a * Polynomial.X ^ b * ∏ i, d.ell i ^ (τ i - β i)).coeff k

def columnCoeff {m : ℕ} {R : Type} [CommRing R] (d : ClearedData m R) (z : Fin m → R)
    (τ α : Fin m → ℕ) : R :=
  ∏ i, (d.L i : R) ^ (d.e i - τ i) * ((α i).choose (τ i) : R) *
    z i ^ (α i - τ i)

def exponent {m : ℕ} (n β τ : Fin m → ℕ) : ℕ := ∑ i, n i * (τ i - β i)

theorem rowCoeff_eq_zero {m : ℕ} {R : Type} [CommRing R] (d : ClearedData m R) (c : Fin m → ℕ)
    (k a b : ℕ) (β τ : Fin m → ℕ) (h : ¬ ∀ i, β i ≤ τ i) :
    rowCoeff d c k a b β τ = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hz : (∏ j, (c j : R) ^ (τ j - β j) * (d.L j : R) ^ β j *
      ((τ j).choose (β j) : R)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
  simp [rowCoeff, hz]

private theorem columnCoeff_eq_zero {m : ℕ} {R : Type} [CommRing R] (d : ClearedData m R) (z : Fin m → R)
    (τ α : Fin m → ℕ) (h : ¬ ∀ i, τ i ≤ α i) :
    columnCoeff d z τ α = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])

theorem cleared_entry_expansion {m : ℕ} (S : ℕ) (T : Fin m → ℕ) (lambda : Gaussian)
    (p : Fin m → ℤ) (d : ClearedData m)
    (base : ℕ) (c n : Fin m → ℕ) (hqn : ∀ i, d.q i = c i * base ^ n i)
    (hq : ∀ i, d.q i ≠ 0)
    (hx : d.x.map gaussianCast = baseTrunc S)
    (hℓ : ∀ i, (d.ell i).map gaussianCast = Polynomial.C (d.L i : ℂ) * logTrunc (T i))
    (k a b : ℕ) (β α : Fin m → ℕ) (hα : ∀ i, α i ≤ d.e i) :
    ((∏ i, (d.L i : ℂ) ^ d.e i) *
      ((∏ i, (d.q i : ℂ) ^ α i) / (∏ i, (d.q i : ℂ) ^ β i))) *
      entry S T (gaussianCast lambda) p d.q k a b β α =
      gaussianCast (∑ τ : (∀ i, Fin (α i + 1)),
        ((base : Gaussian) ^ exponent n β (fun i => τ i) *
          rowCoeff d c k a b β (fun i => τ i)) *
            columnCoeff d (fun i => lambda * (p i : Gaussian)) (fun i => τ i) α) := by
  classical
  by_cases hβ : ∀ i, β i ≤ α i
  swap
  · rw [entry_eq_zero_of_not_le S T (gaussianCast lambda) p d.q k a b β α hβ, mul_zero]
    have hz : ∀ τ : (∀ i, Fin (α i + 1)), ¬ ∀ i, β i ≤ (τ i : ℕ) := by
      intro τ hh
      exact hβ (fun i => (hh i).trans (Nat.le_of_lt_succ (τ i).isLt))
    simp [rowCoeff_eq_zero, hz]
  have hRatio : (∏ i, (d.q i : ℂ) ^ α i) / (∏ i, (d.q i : ℂ) ^ β i) =
      ∏ i, (d.q i : ℂ) ^ (α i - β i) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ =>
      (pow_sub₀ _ (by exact_mod_cast hq i) (hβ i)).symm
  let Q : Fin m → Polynomial ℂ := fun i => Polynomial.C (d.q i : ℂ) * logTrunc (T i)
  let Z : Fin m → Polynomial ℂ := fun i => Polynomial.C (gaussianCast lambda * (p i : ℂ))
  have hscale (i : Fin m) :
      Polynomial.C (d.q i : ℂ) * (Polynomial.C (center (gaussianCast lambda) (p i) (d.q i)) +
        logTrunc (T i)) = Z i + Q i :=
    scale_center _ (by exact_mod_cast hq i) _ _
  let X := baseTrunc S ^ a * (Polynomial.X : Polynomial ℂ) ^ b
  have hpoly :
      Polynomial.C ((∏ i, (d.L i : ℂ) ^ d.e i) *
        (∏ i, (d.q i : ℂ) ^ (α i - β i)) * ∏ i, ((α i).choose (β i) : ℂ)) *
          (X * ∏ i, (Polynomial.C (center (gaussianCast lambda) (p i) (d.q i)) +
            logTrunc (T i)) ^ (α i - β i)) =
        X * ∏ i, (Polynomial.C (d.L i : ℂ)) ^ d.e i *
          ((α i).choose (β i) : Polynomial ℂ) * (Z i + Q i) ^ (α i - β i) := by
    simp only [map_mul, map_prod, map_pow, map_natCast, ← hscale, mul_pow,
      Finset.prod_mul_distrib]
    ring
  have hexp := congrArg (fun P : Polynomial ℂ => P.coeff k) hpoly
  simp only [Polynomial.coeff_C_mul] at hexp
  rw [hRatio, entry, ← mul_assoc, hexp]
  have hbin (i : Fin m) :=
    binomial_clearing (Polynomial.C (d.L i : ℂ)) (Z i) (Q i) (d.e i) (α i) (β i) (hα i)
  simp_rw [hbin, Fintype.prod_sum, Finset.mul_sum,
    Polynomial.finsetSum_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [columnCoeff, rowCoeff, map_mul, map_prod, map_pow, map_natCast, map_intCast,
    ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod,
    hx, hℓ]
  have hqsplit : (∏ i, (d.q i : ℂ) ^ ((τ i : ℕ) - β i)) =
      (base : ℂ) ^ exponent n β (fun i => τ i) * ∏ i, (c i : ℂ) ^ ((τ i : ℕ) - β i) := by
    simp only [hqn, Nat.cast_mul, Nat.cast_pow, mul_pow, Finset.prod_mul_distrib,
      ← pow_mul, Finset.prod_pow_eq_pow_sum, exponent]
    ring
  simp only [Q, Z, ← Polynomial.C_eq_natCast, mul_pow, ← map_pow,
    Finset.prod_mul_distrib, ← map_prod]
  rw [show X * _ = Polynomial.C ((∏ i, (d.L i : ℂ) ^ (d.e i - (τ i : ℕ))) *
      (∏ i, ((α i).choose (τ i) : ℂ)) *
      (∏ i, (gaussianCast lambda * (p i : ℂ)) ^ (α i - (τ i : ℕ))) *
      (∏ i, (d.L i : ℂ) ^ β i) * (∏ i, (((τ i : ℕ).choose (β i)) : ℂ)) *
      (∏ i, (d.q i : ℂ) ^ ((τ i : ℕ) - β i))) *
        (X * ∏ i, (Polynomial.C (d.L i : ℂ) * logTrunc (T i)) ^ ((τ i : ℕ) - β i)) by
    simp only [map_mul, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
    ring, Polynomial.coeff_C_mul, hqsplit]
  simp only [mul_pow, Finset.prod_mul_distrib, map_pow, map_natCast, map_prod]
  ring

end LemniscateDyadic
