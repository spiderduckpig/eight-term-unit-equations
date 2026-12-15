module

public import PositiveUnits.Scalar
public import PositiveUnits.Zeta
public import UnitDistance.MixedTower.Geometry.WitnessPrimePairs

/-!
# Paying for every extra prime

Marking a prime adds one rank and one Euler factor. Even after paying
its full contribution to the zeta value on the other side, the net
contribution stays nonnegative for every norm in the window.
-/

@[expose] public section
noncomputable section
open Real NumberField UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower
namespace PositiveUnits

set_option maxHeartbeats 800000

def profit (l σ s : ℝ) (q : ℕ) := gain σ q - primeEulerLog q s - l

def Affordable (W : Cutoff) (l σ : ℝ) : Prop :=
  ∀ q : ℕ, 1 < q → q < W.bound → l ≤ log (1 + ratio σ q)

theorem affordable_basic {l σ : ℝ} (hl : l ≤ 1/17) (h0 : 0 < σ) (hσ : σ < 1/12) :
    Affordable basicCut l σ := by
  intro q hq hc
  change q < 16777216 at hc
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by positivity
  obtain ⟨hx, _⟩ := ratio_bounds h0 hq
  have hp : (1/16:ℝ) ≤ ratio σ q := by
    have he : (q:ℝ)⁻¹ ≤ ratio σ q ^ 6 := by
      rw [ratio, ← Real.rpow_mul_natCast hq0.le, ← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le hq'.le
      push_cast
      linarith
    have hc' : (q:ℝ) < 16777216 := by exact_mod_cast hc
    by_contra! hn
    have h := he.trans_lt (pow_lt_pow_left₀ hn hx.le (by decide : (6:ℕ) ≠ 0))
    rw [inv_lt_iff_one_lt_mul₀ hq0] at h
    linarith
  have he : (17:ℝ)/16 ≤ 1 + ratio σ q := by linarith
  linarith [Real.log_le_log (by norm_num : (0:ℝ) < 17/16) he,
    Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 17/16)]

theorem profit_nonneg {W : Cutoff} {l σ s : ℝ} (hl : Affordable W l σ)
    (h0 : 0 < σ) (hσ : σ < 1/12) (hs : 1 < s)
    {q : ℕ} (hq : 1 < q) (hc : q < W.bound) : 0 ≤ profit l σ s q := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by positivity
  obtain ⟨hx, hx'⟩ := ratio_bounds h0 hq
  have hy : (q:ℝ) ^ (-s) ≤ ratio σ q ^ 2 := by
    rw [ratio, ← Real.rpow_mul_natCast hq0.le]
    apply Real.rpow_le_rpow_of_exponent_le hq'.le
    push_cast
    linarith
  have hd : 1 + ratio σ q ≤ (1 - (q:ℝ) ^ (-s)) / (1 - ratio σ q) := by
    rw [le_div_iff₀ (sub_pos.mpr hx')]
    nlinarith
  have h := (hl q hq hc).trans (Real.log_le_log (by positivity) hd)
  rw [log_div (sub_pos.mpr (prime_rpow_lt_one hq (by linarith : 0 < s))).ne'
    (sub_pos.mpr hx').ne'] at h
  unfold profit gain primeEulerLog
  linarith only [h]

def baseWeight : Fin 4 → ℝ := ![1/32, 1/16, 1/4, 5/32768]

theorem window_lower (F : Type) [Field F] [NumberField F] (W : Cutoff)
    (h : ∀ i : Fin 4, baseWeight i ≤ normalizedPrimeNormCount F (Witness.primeNorm i))
    {l σ s : ℝ} (hl : Affordable W l σ) (h0 : 0 < σ) (hσ : σ < 1/12) (hs : 1 < s) :
    primeGain σ - 3044321/10^9 - l * baseDensity ≤
      ∑ n ∈ window W, normalizedPrimeNormCount F (n+2) * profit l σ s (n+2) := by
  have hsub : ({79,23,2399,254} : Finset ℕ) ⊆ window W := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    have := W.large
    rw [mem_window]
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · have h3 : 1/32 ≤ normalizedPrimeNormCount F 81 := h 0
    have h5 : 1/16 ≤ normalizedPrimeNormCount F 25 := h 1
    have h7 : 1/4 ≤ normalizedPrimeNormCount F 2401 := h 2
    have h2 : 5/32768 ≤ normalizedPrimeNormCount F 256 := h 3
    have e3 := mul_le_mul_of_nonneg_right h3
      (profit_nonneg hl h0 hσ hs (by decide : 1 < 81) (by have := W.large; omega))
    have e5 := mul_le_mul_of_nonneg_right h5
      (profit_nonneg hl h0 hσ hs (by decide : 1 < 25) (by have := W.large; omega))
    have e7 := mul_le_mul_of_nonneg_right h7
      (profit_nonneg hl h0 hσ hs (by decide : 1 < 2401) (by have := W.large; omega))
    have e2 := mul_le_mul_of_nonneg_right h2
      (profit_nonneg hl h0 hσ hs (by decide : 1 < 256) (by have := W.large; omega))
    norm_num [Finset.sum_insert]
    unfold primeGain baseDensity profit
    unfold profit at e3 e5 e7 e2
    linarith only [e3, e5, e7, e2, Analytic.small_euler hs.le]
  · intro n hn _
    exact mul_nonneg (normalizedPrimeNormCount_mem F (q := n+2) (by omega)).1
      (profit_nonneg hl h0 hσ hs (by omega) (mem_window.mp hn))

end PositiveUnits
