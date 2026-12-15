module

public import PositiveUnits.UniformNet

/-!
# The improvement from shifting the Euler product

At σ = 1/16 put x = q^(1/128). The exponential of the drop
in the local gain is 1 + 1/(x + ⋯ + x^16).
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

def dropAt (σ : ℝ) (q : ℕ) := gain σ q - gain (σ+1/256) q

theorem drop_nn {σ : ℝ} (hs : 0 < σ) {q : ℕ} (hq : 1 < q) : 0 ≤ dropAt σ q := by
  unfold dropAt gain
  have hr := ratio_bounds hs hq
  have hh : ratio (σ+1/256) q ≤ ratio σ q :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.le) (by linarith)
  linarith only [Real.log_le_log (sub_pos.mpr hr.2) (sub_le_sub_left hh 1)]

private theorem power_gap {x v : ℝ} (hx : 1 < x)
    (hs : v * x * (∑ i ∈ range 16, x^i) < 1) :
    (1+v) * (1 - (x^16)⁻¹) < 1 - (x^17)⁻¹ := by
  have h := mul_lt_mul_of_pos_right hs (sub_pos.mpr hx)
  rw [mul_assoc,geom_sum_mul] at h
  have hp : 0 < x := by linarith
  field_simp
  linarith only [h]

private theorem compare {q : ℕ} (hq : 1 < q) (a v c : ℝ) (ha : 0 < a)
    (hv : 0 ≤ v) (hc : c ≤ 2*v/(v+2)) (h : (q:ℝ) ≤ a^128)
    (hs : v * a * (∑ i ∈ range 16, a^i) < 1) : c < dropAt (1/16) q := by
  let x := (q:ℝ)^((1:ℝ)/128)
  have hq0 : 0 < (q:ℝ) := by positivity
  have hx : 1 < x :=
    Real.one_lt_rpow (by exact_mod_cast hq) (by norm_num)
  have hp : 0 < x := by linarith
  have hxa : x ≤ a := by
    apply le_of_pow_le_pow_left₀ (show (128:ℕ) ≠ 0 by decide) ha.le
    unfold x
    rw [← Real.rpow_mul_natCast hq0.le,show (1:ℝ)/128*↑(128:ℕ) = 1 by norm_num,
      Real.rpow_one]
    exact h
  have ht : v * x * (∑ i ∈ range 16, x^i) < 1 :=
    lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hxa hv)
      (sum_le_sum fun i _ => pow_le_pow_left₀ hp.le hxa i) (by positivity) (by positivity)) hs
  have h₁ : ratio (1/16) q = (x^16)⁻¹ := by
    rw [ratio,Real.rpow_neg hq0.le]
    unfold x
    rw [← Real.rpow_mul_natCast hq0.le,show (1:ℝ)/128*↑(16:ℕ) = 2*(1/16) by norm_num]
  have h₂ : ratio (1/16+1/256) q = (x^17)⁻¹ := by
    rw [ratio,Real.rpow_neg hq0.le]
    unfold x
    rw [← Real.rpow_mul_natCast hq0.le,show (1:ℝ)/128*↑(17:ℕ) = 2*(1/16+1/256) by norm_num]
  have hd := sub_pos.mpr (ratio_bounds (by norm_num : (0:ℝ) < 1/16) hq).2
  have hn := sub_pos.mpr (ratio_bounds (by norm_num : (0:ℝ) < 1/16+1/256) hq).2
  have hg : 1+v < (1-ratio (1/16+1/256) q)/(1-ratio (1/16) q) := by
    rw [lt_div_iff₀ hd,h₁,h₂]
    exact power_gap hx ht
  have hl := Real.log_lt_log (by positivity) hg
  rw [Real.log_div hn.ne' hd.ne'] at hl
  unfold dropAt gain
  linarith only [hl,hc,Real.le_log_one_add_of_nonneg hv]

private theorem near_drop {q : ℕ} (hq : 1 < q) {c : ℝ} (hc : c < dropAt (1/16) q) :
    ∀ᶠ σ in 𝓝[>] (1/16:ℝ), c ≤ dropAt σ q := by
  have hf : ContinuousAt (fun σ => ratio (σ+1/256) q) (1/16) := by
    have hp : (q : ℝ) ≠ 0 := by positivity
    unfold ratio
    fun_prop
  have hv : ContinuousAt (fun σ => dropAt σ q) (1/16) :=
    (cont_gain q hq).sub ((continuousAt_const.sub hf).log
      (sub_pos.mpr (ratio_bounds (by norm_num : (0:ℝ) < 1/16+1/256) hq).2).ne').neg
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hv (lt_mem_nhds hc))] with σ h
  exact le_of_lt h

structure Shift (σ : ℝ) : Prop where
  broad : ∀ q : ℕ, 1 < q → q ≤ 2401 → 0.035 ≤ dropAt σ q
  small : ∀ q : ℕ, 1 < q → q ≤ 81 → 0.044 ≤ dropAt σ q

theorem shift_near : ∀ᶠ σ in 𝓝[>] (1/16:ℝ), Shift σ := by
  have h1 : ∀ᶠ σ in 𝓝[>] (1/16:ℝ), ∀ q ∈ Finset.Icc 2 2401, 0.035 ≤ dropAt σ q := by
    apply (eventually_all_finset _).2
    intro q h
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp h
    apply near_drop hl
    apply compare hl 1.063 0.0357
    · norm_num
    · norm_num
    · norm_num
    · exact (Nat.cast_le (α:=ℝ) |>.mpr hh).trans (by norm_num)
    · norm_num [Finset.sum_range_succ]
  have h2 : ∀ᶠ σ in 𝓝[>] (1/16:ℝ), ∀ q ∈ Finset.Icc 2 81, 0.044 ≤ dropAt σ q := by
    apply (eventually_all_finset _).2
    intro q h
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp h
    apply near_drop hl
    apply compare hl 1.035 0.045
    · norm_num
    · norm_num
    · norm_num
    · exact (Nat.cast_le (α:=ℝ) |>.mpr hh).trans (by norm_num)
    · norm_num [Finset.sum_range_succ]
  filter_upwards [h1,h2] with σ a b
  exact ⟨fun q h hu => a q (Finset.mem_Icc.mpr ⟨h,hu⟩),
    fun q h hu => b q (Finset.mem_Icc.mpr ⟨h,hu⟩)⟩

end PositiveUnits.Uniform
