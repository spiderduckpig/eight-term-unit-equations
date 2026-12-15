module

public import PositiveUnits.PhysicalChecks

/-!
# Shifted upper bound for the cross term

Each entry is verified by integer powers. The local comparison
uses the unnormalized weights, removing a common denominator.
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

namespace PositiveUnits.Physical

open Moment
open Mix (Digit Pick one whereAt at_place sum_by_place)

namespace Shifted

def table : Digit 2 → Digit 15 → ℕ :=
  ![![
      850680,1002516,1052339,1079143,1096172,1108025,1116775,1123511,
      1128862,1133217,1136832,1139882,1142490,1144746,1146717,1148454],
    ![
      802702,870803,883851,889443,892553,894534,895906,896914,
      897684,898293,898786,899193,899535,899826,900078,900297],
    ![
      771028,814527,821720,824689,826310,827332,828035,828549,
      828940,829248,829497,829702,829874,830021,830147,830257]]

def cert (i : Digit 2) (j : Digit 15) := (table i j : ℝ) / 1000000

set_option maxHeartbeats 40000000 in
theorem point (i : Digit 2) (j : Digit 15) :
    (HK 2).base false (i,j) ^ ((2:ℝ)*(1/16 + 1/256)) ≤ cert i j := by
  apply le_of_pow_le_pow_left₀ (show (128:ℕ) ≠ 0 by decide)
    (by unfold cert; positivity)
  rw [← Real.rpow_mul_natCast ((HK 2).base_pos _ _).le,
    show (2:ℝ)*(1/16+1/256)*(↑(128:ℕ):ℝ) = (↑(17:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  fin_cases i <;> fin_cases j <;> norm_num [Blend.base,HK,H,K,Blend.times,slow,fast,rate,
    frequency,spacing,cert,table]

set_option maxHeartbeats 40000000 in
theorem weighted :
    (∑ i : Digit 2, ∑ j : Digit 15,
      ((H 2).p false i * localWeight false j) * cert i j) < 1.0004 * localMass 15 false := by
  norm_num [H,frac,localMass,localWeight,amp,rate,frequency,spacing,cert,table,
    Digit,Fin.sum_univ_succ,Nat.choose]

theorem result : (HK 2).ratio false (1/16 + 1/256) < 1.0004 := by
  rw [ratio_HK, div_lt_iff₀ (localMass_pos _ _)]
  refine lt_of_le_of_lt ?_ weighted
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (point i j)
    (mul_pos ((H 2).hp _ _) (localWeight_pos _ _)).le

end Shifted

end PositiveUnits.Physical
