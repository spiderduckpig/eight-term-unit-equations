module

public import PositiveUnits.DyadicFees

/-!
# Paying for the Euler factors omitted at a rank cutoff

The choice of the k largest gains introduces a threshold t. Even a
prime that is below threshold can be paid for with the weighted prime
budget. This way the number of extra primes in the window is immaterial.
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

namespace PositiveUnits.Dyadic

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

private theorem by_range (hq : 1 < q) (hs : 1 ≤ s)
    {x y : ℝ} (l : ℕ) (r z : ℚ) (hl : l ≤ q)
    (hr : 0 < r) (_hz : 0 < z) (hl' : 0 < l) (hr' : r^2 ≤ l)
    (hz' : z ≤ logLo l) (hy : 0 ≤ y) (hy' : y ≤ x)
    (h : 1 ≤ z * ((r:ℝ)+1) * y) :
    primeEulerLog q s ≤ cost q * x := by
  have hu : (1:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hh := UnitDistance.Octic.Critical.sqrt_pos hu
  have he : (r:ℝ) ≤ √(q:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact le_trans (b:=(l:ℝ)) (by exact_mod_cast hr') (by exact_mod_cast hl)
  have hz₀ : (z:ℝ) ≤ log q := by
    have ht := log_ge_of_le_logLo (y:=l) (lo:=z) (by positivity) hz'
    push_cast at ht
    exact ht.trans (Real.log_le_log (by positivity) (by exact_mod_cast hl))
  have ht : 1 ≤ log q * (√(q:ℝ)+1) * x :=
    h.trans (mul_le_mul (mul_le_mul hz₀ (by linarith) (by positivity)
      (log_pos hu).le) hy' hy (mul_nonneg (log_pos hu).le (by positivity)))
  have hp : 0 < √(q:ℝ)-1 := sub_pos.mpr hh
  have hq' : (q:ℝ)-1 = (√(q:ℝ)-1)*(√(q:ℝ)+1) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) q)]
  refine (euler_upper hq hs).trans ?_
  rw [cost,hq']
  have hy₁ : 0 < √(q:ℝ)+1 := by positivity
  field_simp
  nlinarith only [ht]

theorem tail_charge (h : cutoff.bound ≤ q) (hs : 1 ≤ s) :
    primeEulerLog q s ≤ cost q / 310 := by
  change 2402 ≤ q at h
  rw [div_eq_mul_one_div]
  apply by_range (by omega) hs (y:=1/310) 2001 44 (69/10) (by omega)
  · norm_num
  · norm_num
  · decide
  · norm_num
  · decide +kernel
  · norm_num
  · exact le_rfl
  · norm_num

theorem inner_charge (f : Fees σ) (hσ : 0 < σ)
    (hq : 1 < q) (hh : q < cutoff.bound) (hs : 1 ≤ s) :
    primeEulerLog q s ≤ cost q * (1/310 + (gain σ q - base)/2) := by
  change q < 2402 at hh
  by_cases h0 : q ≤ 4
  · have ha : 1.8 ≤ gain σ q := f.at4.trans (gain_mono hσ hq (by omega))
    apply by_range hq hs (y:=1/310 + (1.8-base)/2) 2 (14/10) (69/100) (by omega)
    · norm_num
    · norm_num
    · decide
    · norm_num
    · decide +kernel
    · norm_num [base]
    · linarith only [ha]
    · norm_num [base]
  by_cases h1 : q ≤ 64
  · have ha : 0.89 ≤ gain σ q := f.at64.trans (gain_mono hσ hq (by omega))
    apply by_range hq hs (y:=1/310 + (0.89-base)/2) 5 (22/10) (160/100) (by omega)
    · norm_num
    · norm_num
    · decide
    · norm_num
    · decide +kernel
    · norm_num [base]
    · linarith only [ha]
    · norm_num [base]
  by_cases h2 : q ≤ 1000
  · have ha : 0.54 ≤ gain σ q := f.at1000.trans (gain_mono hσ hq (by omega))
    apply by_range hq hs (y:=1/310 + (0.54-base)/2) 65 (80/10) (415/100) (by omega)
    · norm_num
    · norm_num
    · decide
    · norm_num
    · decide +kernel
    · norm_num [base]
    · linarith only [ha]
    · norm_num [base]
  by_cases h3 : q ≤ 2000
  · have ha : 0.485 ≤ gain σ q := f.at2000.trans (gain_mono hσ hq (by omega))
    apply by_range hq hs (y:=1/310 + (0.485-base)/2) 1001 (310/10) (621/100) (by omega)
    · norm_num
    · norm_num
    · decide
    · norm_num
    · decide +kernel
    · norm_num [base]
    · linarith only [ha]
    · norm_num [base]
  · have ha : 0.4746 ≤ gain σ q := f.at2401.trans (gain_mono hσ hq (by omega))
    apply by_range hq hs (y:=1/310 + (0.4746-base)/2) 2001 (440/10) (690/100) (by omega)
    · norm_num
    · norm_num
    · decide
    · norm_num
    · decide +kernel
    · norm_num [base]
    · linarith only [ha]
    · norm_num [base]

def surplus (σ s t : ℝ) (q : ℕ) :=
  max (gain σ q - t) 0 - primeEulerLog q s + cost q / 310 + cost q / 2 * (t - base)

theorem surplus_nn (f : Fees σ) (hσ : 0 < σ)
    (hq : 1 < q) (hh : q < cutoff.bound) (hs : 1 ≤ s) : 0 ≤ surplus σ s t q := by
  have he := inner_charge f hσ hq hh hs
  have hp : 0 < cost q := cost_pos (by exact_mod_cast hq)
  have h := le_max_left (gain σ q - t) (0:ℝ)
  have ht := mul_le_mul_of_nonneg_left h hp.le
  have hh' := mul_le_mul_of_nonneg_right (unit_cost_le hq) (le_max_right (gain σ q - t) (0:ℝ))
  unfold surplus
  linarith only [he,ht,hh']

theorem surplus_ge (hq : 1 < q) (hs : 1 ≤ s) (ht : base ≤ t) :
    gain σ q - t - 1/((q:ℝ)-1) ≤ surplus σ s t q := by
  have hp : 0 < cost q := cost_pos (by exact_mod_cast hq)
  unfold surplus
  linarith only [hp,le_max_left (gain σ q - t) (0:ℝ),euler_upper hq hs,
    mul_nonneg hp.le (sub_nonneg.mpr ht)]

end PositiveUnits.Dyadic
