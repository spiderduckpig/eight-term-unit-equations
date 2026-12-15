module

public import PositiveUnits.UniformRatio

/-!
# Termwise comparison with the certified sums
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open NumberField NumberField.InfinitePlace DedekindResidue
open NumberField.mixedEmbedding NumberField.Units NumberField.Units.dirichletUnitTheorem
open MeasureTheory Real Filter Topology Finset
open scoped Classical nonZeroDivisors ENNReal Real

namespace PositiveUnits.Uniform

open Moment
open Mix (one whereAt at_place sum_by_place)

open Physical (Blend)
open Cert

theorem mixed_result : 1.4071194 < HK.ratio false (1/16) := by
  rw [ratio_HK]
  let g := fun s => input (fun x => down (s*x) (128*(s+2*x)) 1 8)
  refine lt_of_lt_of_le ?_ (lower_avg (fun s => inner s (1/16)) g ((den:ℝ)*unit)
    (mul_pos den_pos unit_pos) (fun s hs => (inner_pos s hs _).le) ?_)
  · change _ < (mixed:ℝ)/_
    rw [mixed_eq,high_eq]
    norm_num [den,unit]
  · intro s hs
    dsimp only [g]
    rw [input_sum,inner]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (H.hp _ _).le
    have h := down_le (s*Cert.width i) (128*(s+2*Cert.width i)) 1 8 (by positivity) (by decide)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h
    rw [show (2:ℝ)*(1/16) = 1/8 by norm_num]
    exact h

theorem shifted_result : HK.ratio false (1/16+1/256) < 1.4386 := by
  rw [ratio_HK]
  let g := fun s => input (fun x => up (s*x) (128*(s+2*x)) 17 128)
  refine lt_of_le_of_lt (upper_avg (fun s => inner s (1/16+1/256)) g ((den:ℝ)*unit)
    (mul_pos den_pos unit_pos) (fun s hs => (inner_pos s hs _).le) ?_) ?_
  · intro s hs
    dsimp only [g]
    rw [input_sum,inner]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (H.hp _ _).le
    have h := le_up (s*Cert.width i) (128*(s+2*Cert.width i)) 17 128 (by positivity) (by decide)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h
    rw [show (2:ℝ)*(1/16+1/256) = 17/128 by norm_num]
    exact h
  · change (shifted:ℝ)/_ < _
    rw [shifted_eq,low_eq]
    norm_num [den,unit]

theorem dual_result : K.ratio false (1/16) < 1.605 := by
  rw [ratio_K]
  refine lt_of_le_of_lt (upper_avg (fun s => ((s:ℝ)/256)^((2:ℝ)*(1/16)))
    (fun s => up s 256 1 8) unit unit_pos (fun _ _ => by positivity) ?_) ?_
  · intro s hs
    have h := le_up s 256 1 8 (by decide) (by decide)
    simp only [Nat.cast_ofNat,Nat.cast_one] at h
    rw [show (2:ℝ)*(1/16) = 1/8 by norm_num]
    exact h
  · change (dual:ℝ)/_ < _
    rw [dual_eq,low_eq]
    norm_num [unit]

theorem first_result : H.ratio false (1/16) < 1.604 := by
  refine lt_of_le_of_lt (b := (Cert.first:ℝ) / ((den:ℝ)*unit)) ?_ ?_
  · rw [Cert.first,input_sum]
    simp only [Blend.ratio,Bool.false_eq_true,ite_false,H_base]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (H.hp _ _).le
    have h := le_up (Cert.width i) 128 1 8 (by decide) (by decide)
    simp only [Nat.cast_ofNat,Nat.cast_one] at h
    rw [show (2:ℝ)*(1/16) = 1/8 by norm_num]
    exact h
  · rw [first_eq]
    norm_num [den,unit]

theorem second_result : HH.ratio false (1/16) < 1.407116 := by
  refine lt_of_le_of_lt (b := (second:ℝ) / ((den:ℝ)*(den*unit:ℝ))) ?_ ?_
  · rw [second,input_sum]
    simp only [Blend.ratio,Fintype.sum_prod_type,Bool.false_eq_true,ite_false,HH_base]
    refine sum_le_sum fun i _ => ?_
    rw [input_sum,Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    change H.p false i * H.p false j * _ ≤ _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (H.hp _ _).le) (H.hp _ _).le
    have hi := width_pos i
    have h := le_up (Cert.width i*Cert.width j) (128*(Cert.width i+Cert.width j))
      1 8 (by positivity) (by decide)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h
    rw [show (2:ℝ)*(1/16) = 1/8 by norm_num]
    exact h
  · rw [second_eq]
    norm_num [den,unit]

end PositiveUnits.Uniform
