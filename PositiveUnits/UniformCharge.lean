module

public import PositiveUnits.UniformChoice

/-!
# The omitted primes at a large or small rank threshold
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Real Topology Finset
open UnitDistance.NumberFieldAnalysis UnitDistance.Octic.Critical
open UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics
open scoped Classical

namespace PositiveUnits.Uniform

open PositiveUnits.Dyadic (Fees gain_mono)

variable {q : ℕ} {s σ t : ℝ}

private theorem unit_cost_le (hq : 1 < q) : cost q ≤ 2 := by
  have hu : (1:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hh := UnitDistance.Octic.Critical.sqrt_pos hu
  have hp : 0 < √(q:ℝ) := by positivity
  rw [cost,div_le_iff₀ (sub_pos.mpr hh)]
  have he := Real.log_pow (√(q:ℝ)) 2
  rw [Real.sq_sqrt (by positivity)] at he
  push_cast at he
  linarith only [he,Real.log_le_sub_one_of_pos hp]

theorem earn (hσ : 0 < σ) (hσ' : σ < 6251/100000) (ha : Affordable basicCut 0.1 σ)
    (hq : 1 < q) (hw : q < basicCut.bound) (hs : 1 < s) :
    0.1 ≤ gain σ q - primeEulerLog q s := by
  exact sub_nonneg.mp (show 0 ≤ profit 0.1 σ s q from
    profit_nonneg ha hσ (by linarith) hs hq hw)

def largeSurplus (σ s t : ℝ) (q : ℕ) :=
  excess σ t q - primeEulerLog q s + cost q/2*t

theorem large_nn (f : Fees σ) (hσ : 0 < σ) (hσ' : σ < 6251/100000) (ha : Affordable basicCut 0.1 σ)
    (hq : 1 < q) (hw : q < basicCut.bound) (hs : 1 < s) :
    0 ≤ largeSurplus σ s t q := by
  have hp : 0 < cost q := cost_pos (by exact_mod_cast hq)
  have hh : primeEulerLog q s ≤ cost q/2 * gain σ q := by
    by_cases h : q < Dyadic.cutoff.bound
    · refine (Dyadic.inner_charge f hσ hq h hs.le).trans ?_
      rw [div_mul_eq_mul_div,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hp.le
      unfold Dyadic.base
      linarith
    · have hg := earn hσ hσ' ha hq hw hs
      have he := primeEulerLog_nonneg hq (zero_lt_one.trans hs)
      refine (Dyadic.tail_charge (le_of_not_gt h) hs.le).trans ?_
      linarith only [mul_le_mul_of_nonneg_left (show 0.1 ≤ gain σ q by linarith) hp.le,hp]
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (gain σ q-t) 0) hp.le
  have h₂ := mul_le_mul_of_nonneg_right (unit_cost_le hq) (le_max_right (gain σ q-t) 0)
  unfold largeSurplus excess
  linarith only [hh,h₁,h₂]

theorem large_net (ht : 0 ≤ t) (hq : 1 < q) :
    gain σ q - primeEulerLog q s - t ≤ largeSurplus σ s t q := by
  have hp : 0 < cost q := cost_pos (by exact_mod_cast hq)
  unfold largeSurplus excess
  linarith only [le_max_left (gain σ q-t) (0:ℝ),mul_nonneg hp.le ht]

/-- For the shorter list, a direct bound is cheaper than the weighted prime sum. -/
theorem low_price (f : Fees σ) (hσ : 0 < σ) (hq : 1 < q) (hs : 1 < s) :
    primeEulerLog q s ≤ max (gain σ q - 0.4748) 0 + 0.0005 := by
  have hp := euler_upper hq hs.le
  have hu (n : ℕ) (hn : n ≤ q) (hn' : 1 < n) :
      primeEulerLog q s ≤ 1/((n:ℝ)-1) :=
    hp.trans (one_div_le_one_div_of_le (by
      have : (1:ℝ) < n := by exact_mod_cast hn'
      linarith) (sub_le_sub (Nat.cast_le (α:=ℝ) |>.mpr hn) le_rfl))
  have hx := le_max_left (gain σ q - 0.4748) (0:ℝ)
  by_cases h : q ≤ 4
  · have hh := f.at4.trans (gain_mono hσ hq h)
    have h₀ := hu 2 (by omega) (by decide)
    norm_num at h₀
    linarith
  by_cases h1 : q ≤ 64
  · have hh := f.at64.trans (gain_mono hσ hq h1)
    have h₀ := hu 5 (by omega) (by decide)
    norm_num at h₀
    linarith
  by_cases h2 : q ≤ 1000
  · have hh := f.at1000.trans (gain_mono hσ hq h2)
    have h₀ := hu 65 (by omega) (by decide)
    norm_num at h₀
    linarith
  by_cases h3 : q ≤ 2000
  · have hh := f.at2000.trans (gain_mono hσ hq h3)
    have h₀ := hu 1001 (by omega) (by decide)
    norm_num at h₀
    linarith
  have h₀ := hu 2001 (by omega) (by decide)
  norm_num at h₀
  linarith only [h₀,le_max_right (gain σ q - 0.4748) (0:ℝ)]

def extra (t : ℝ) := max (t-0.4748) 0

def smallSurplus (σ s t : ℝ) (q : ℕ) :=
  excess σ t q - primeEulerLog q s + (0.0005 + extra t)

theorem small_nn (f : Fees σ) (hσ : 0 < σ) (hq : 1 < q) (hs : 1 < s) :
    0 ≤ smallSurplus σ s t q := by
  have he : max (gain σ q-0.4748) 0 ≤ excess σ t q + extra t := by
    unfold excess extra
    exact max_le (by linarith only [le_max_left (gain σ q-t) (0:ℝ),le_max_left (t-0.4748) (0:ℝ)])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  unfold smallSurplus
  linarith only [low_price f hσ hq hs,he]

theorem small_net (σ s t : ℝ) (q : ℕ) :
    gain σ q - primeEulerLog q s - t + (0.0005 + extra t) ≤ smallSurplus σ s t q := by
  unfold smallSurplus excess
  linarith only [le_max_left (gain σ q-t) (0:ℝ)]

theorem small_seven (f : Fees σ) :
    gain σ 2401 - primeEulerLog 2401 s - t + (0.0005 + extra t) + extra t ≤
      smallSurplus σ s t 2401 := by
  unfold smallSurplus excess extra
  rcases le_total t 0.4748 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [le_max_left (gain σ 2401 - t) (0:ℝ)]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [le_max_right (gain σ 2401 - t) (0:ℝ),f.seven]

end PositiveUnits.Uniform
