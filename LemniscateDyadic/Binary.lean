import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace LemniscateDyadic.Binary

private theorem rounding (x : ℝ) (n : ℕ) :
    ∃ p : ℤ, |(2 : ℝ) ^ n * x - (p : ℝ)| < 1 := by
  let y := (2 : ℝ) ^ n * x
  exact ⟨⌊y⌋, by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
    linarith [Int.lt_floor_add_one y]⟩

private theorem scale (x : ℝ) (p : ℤ) (n : ℕ) :
    (2 : ℝ) ^ n * |x - (p : ℝ) / (2 : ℝ) ^ n| =
      |(2 : ℝ) ^ n * x - (p : ℝ)| := by
  have h : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [← abs_of_pos h, ← abs_mul, abs_of_pos h]
  congr 1
  field_simp

private theorem rpow_neg_nat (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

theorem sharp (x : ℝ) (n : ℕ) :
    ∃ p : ℤ, |x - (p : ℝ) / (2 : ℝ) ^ n| < (2 : ℝ) ^ (-(n : ℝ)) := by
  obtain ⟨p, hp⟩ := rounding x n
  exact ⟨p, by
    rw [rpow_neg_nat, ← one_div, lt_div_iff₀ (by positivity)]
    rwa [mul_comm, scale]⟩

theorem pure_of_partly (x : ℝ)
    (h : ∀ (δ ν : ℝ), 0 ≤ δ → δ < 1 → 1 + δ < ν →
      ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * 2 ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) < |x - (p : ℝ) / (q : ℝ)|) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      (2 : ℝ) ^ (-(1 + ε) * (n : ℝ)) < |x - (p : ℝ) / (2 : ℝ) ^ n| := by
  intro ε hε
  obtain ⟨Q, _, hQ⟩ := h 0 (1 + ε) le_rfl zero_lt_one (by linarith)
  refine ⟨Q, fun n hn p => ?_⟩
  have hn' : Q ≤ 2 ^ n := hn.trans (Nat.lt_two_pow_self (n := n)).le
  have hb := hQ p (2 ^ n) 1 n hn' le_rfl (by simp) (by simp)
  have he : ((2 : ℝ) ^ n) ^ (-(1 + ε)) = (2 : ℝ) ^ (-(1 + ε) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ)]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, he] using hb

theorem exponents (x : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      (2 : ℝ) ^ (-(1 + ε) * (n : ℝ)) < |x - (p : ℝ) / (2 : ℝ) ^ n|) :
    (sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |x - (p : ℝ) / (2 : ℝ) ^ n| < (2 : ℝ) ^ (-(n : ℝ) * ν)} = 1) ∧
    (sSup {v : ℝ | 0 ≤ v ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |(2 : ℝ) ^ n * x - (p : ℝ)| < (2 : ℝ) ^ (-(n : ℝ) * v)} = 0) := by
  let S : Set ℝ := {ν | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
    |x - (p : ℝ) / (2 : ℝ) ^ n| < (2 : ℝ) ^ (-(n : ℝ) * ν)}
  let T : Set ℝ := {v | 0 ≤ v ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
    |(2 : ℝ) ^ n * x - (p : ℝ)| < (2 : ℝ) ^ (-(n : ℝ) * v)}
  have hS : (1 : ℝ) ∈ S := ⟨by norm_num, fun N => ⟨N, le_rfl, by simpa using sharp x N⟩⟩
  have hT : (0 : ℝ) ∈ T := ⟨le_rfl, fun N => ⟨N, le_rfl, by simpa using rounding x N⟩⟩
  have hSupper : (1 : ℝ) ∈ upperBounds S := by
    intro ν hν
    by_contra! hlarge
    obtain ⟨N, hN⟩ := h (ν - 1) (by linarith)
    obtain ⟨n, hn, p, hp⟩ := hν.2 N
    have hb := hN n hn p
    have he : -(1 + (ν - 1)) * (n : ℝ) = -(n : ℝ) * ν := by ring
    rw [he] at hb
    exact (not_lt_of_ge hb.le) hp
  have hTupper : (0 : ℝ) ∈ upperBounds T := by
    intro v hv
    by_contra! hpositive
    have hvS : 1 + v ∈ S := by
      refine ⟨by linarith, fun N => ?_⟩
      obtain ⟨n, hn, p, hp⟩ := hv.2 N
      refine ⟨n, hn, p, ?_⟩
      rw [← scale, mul_comm] at hp
      have hb := (lt_div_iff₀ (show 0 < (2 : ℝ) ^ n by positivity)).2 hp
      have he : (2 : ℝ) ^ (-(n : ℝ) * (1 + v)) =
          (2 : ℝ) ^ (-(n : ℝ) * v) / (2 : ℝ) ^ n := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num)]
        congr 1
        ring
      rwa [he]
    have := hSupper hvS
    linarith
  exact ⟨le_antisymm (csSup_le ⟨1, hS⟩ hSupper) (le_csSup ⟨1, hSupper⟩ hS),
    le_antisymm (csSup_le ⟨0, hT⟩ hTupper) (le_csSup ⟨0, hTupper⟩ hT)⟩

end LemniscateDyadic.Binary
