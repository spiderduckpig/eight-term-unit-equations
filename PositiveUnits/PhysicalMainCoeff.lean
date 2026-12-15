module

public import PositiveUnits.PhysicalChecks

/-!
# Lower bound for the main cross term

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

namespace Lower

def table : Digit 2 → Digit 15 → ℕ :=
  ![![
      858810,1002367,1049185,1074317,1090266,1101358,1109542,1115840,
      1120841,1124910,1128287,1131136,1133572,1135679,1137519,1139140],
    ![
      813146,877918,890293,895593,898540,900417,901717,902671,
      903401,903977,904444,904830,905154,905430,905668,905875],
    ![
      782911,824415,831265,834092,835635,836608,837277,837765,
      838138,838431,838668,838863,839027,839166,839286,839391]]

def cert (i : Digit 2) (j : Digit 15) := (table i j : ℝ) / 1000000

set_option maxHeartbeats 40000000 in
theorem point (i : Digit 2) (j : Digit 15) :
    cert i j ≤ (HK 2).base false (i,j) ^ ((2:ℝ)*(1/16)) := by
  apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide)
    (Real.rpow_pos_of_pos ((HK 2).base_pos _ _) _).le
  rw [← Real.rpow_mul_natCast ((HK 2).base_pos _ _).le,
    show (2:ℝ)*(1/16)*(↑(8:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  fin_cases i <;> fin_cases j <;> norm_num [Blend.base,HK,H,K,Blend.times,slow,fast,rate,
    frequency,spacing,cert,table]

set_option maxHeartbeats 40000000 in
theorem weighted :
    localMass 15 false < (∑ i : Digit 2, ∑ j : Digit 15,
      ((H 2).p false i * localWeight false j) * cert i j) := by
  norm_num [H,frac,localMass,localWeight,amp,rate,frequency,spacing,cert,table,
    Digit,Fin.sum_univ_succ,Nat.choose]

theorem result : 1 < (HK 2).ratio false (1/16) := by
  rw [ratio_HK, lt_div_iff₀ (localMass_pos _ _),one_mul]
  refine weighted.trans_le ?_
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (point i j)
    (mul_pos ((H 2).hp _ _) (localWeight_pos _ _)).le

end Lower

end PositiveUnits.Physical
