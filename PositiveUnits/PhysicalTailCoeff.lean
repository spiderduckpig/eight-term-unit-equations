module

public import PositiveUnits.PhysicalChecks

/-!
# The contribution from small h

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

namespace Cut

def table : Digit 1 → Digit 15 → ℕ :=
  ![![
      863614,1022982,1081681,1115839,1138843,1155593,1168413,1178577,
      1186851,1193728,1199539,1204518,1208834,1212612,1215949,1218917],
    ![
      816058,883803,896992,902672,905838,907858,909259,910288,
      911075,911697,912201,912618,912968,913266,913523,913747]]

def cert (i : Digit 1) (j : Digit 15) := (table i j : ℝ) / 1000000

set_option maxHeartbeats 40000000 in
theorem point (i : Digit 1) (j : Digit 15) :
    (HK 1).base false (i,j) ^ ((2:ℝ)*(1/16)) ≤ cert i j := by
  apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide)
    (by unfold cert; positivity)
  rw [← Real.rpow_mul_natCast ((HK 1).base_pos _ _).le,
    show (2:ℝ)*(1/16)*(↑(8:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  fin_cases i <;> fin_cases j <;> norm_num [Blend.base,HK,H,K,Blend.times,slow,fast,rate,
    frequency,spacing,cert,table]

set_option maxHeartbeats 40000000 in
theorem weighted :
    (∑ i : Digit 1, ∑ j : Digit 15,
      ((H 1).p false i * localWeight false j) * cert i j) < 1.04637 * localMass 15 false := by
  norm_num [H,frac,localMass,localWeight,amp,rate,frequency,spacing,cert,table,
    Digit,Fin.sum_univ_succ,Nat.choose]

theorem result : (HK 1).ratio false (1/16) < 1.04637 := by
  rw [ratio_HK, div_lt_iff₀ (localMass_pos _ _)]
  refine lt_of_le_of_lt ?_ weighted
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (point i j)
    (mul_pos ((H 1).hp _ _) (localWeight_pos _ _)).le

end Cut

end PositiveUnits.Physical
