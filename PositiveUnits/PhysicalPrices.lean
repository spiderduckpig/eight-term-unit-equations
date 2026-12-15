module

public import PositiveUnits.PhysicalMainCoeff
public import PositiveUnits.PhysicalTailCoeff
public import PositiveUnits.PhysicalShiftCoeff

/-!
# The remaining physical powers and simultaneous strict inequalities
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

private def table3 : Digit 3 → ℕ := ![1107322,901372,837100,799340]
private def cert3 (i : Digit 3) := (table3 i : ℝ) / 1000000

theorem result3 : (H 3).ratio false (1/16) < 1.04486 := by
  have h (i : Digit 3) : (H 3).base false i ^ ((2:ℝ)*(1/16)) ≤ cert3 i := by
    apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide) (by unfold cert3; positivity)
    rw [← Real.rpow_mul_natCast ((H 3).base_pos _ _).le,
      show (2:ℝ)*(1/16)*(↑(8:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    fin_cases i <;> norm_num [Blend.base,H,slow,fast,cert3,table3]
  have he : ∑ i, (H 3).p false i * cert3 i < 1.04486 := by
    norm_num [H,frac,cert3,table3,Digit,Fin.sum_univ_succ,Nat.choose]
  exact lt_of_le_of_lt (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i)
    ((H 3).hp _ _).le) he

private def table4 : Digit 4 → ℕ := ![1068209,894382,833452,796917,771106]
private def cert4 (i : Digit 4) := (table4 i : ℝ) / 1000000

theorem result4 : (H 4).ratio false (1/16) < 1 := by
  have h (i : Digit 4) : (H 4).base false i ^ ((2:ℝ)*(1/16)) ≤ cert4 i := by
    apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide) (by unfold cert4; positivity)
    rw [← Real.rpow_mul_natCast ((H 4).base_pos _ _).le,
      show (2:ℝ)*(1/16)*(↑(8:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    fin_cases i <;> norm_num [Blend.base,H,slow,fast,cert4,table4]
  have he : ∑ i, (H 4).p false i * cert4 i < 1 := by
    norm_num [H,frac,cert4,table4,Digit,Fin.sum_univ_succ,Nat.choose]
  exact lt_of_le_of_lt (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i)
    ((H 4).hp _ _).le) he

structure Prices (σ : ℝ) : Prop where
  main : 1 < (HK 2).ratio false σ
  shifted : (HK 2).ratio false (σ+1/256) < 1.0004
  below : (HK 1).ratio false σ < 1.04637
  above : (H 3).ratio false σ < 1.04486
  square : (H 4).ratio false σ < 1

theorem near : ∀ᶠ σ : ℝ in 𝓝[>] (1/16), Prices σ := by
  have hh : Continuous (fun σ : ℝ => (HK 2).ratio false (σ+1/256)) :=
    ((HK 2).continuous_ratio false).comp (continuous_id.add continuous_const)
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [((HK 2).continuous_ratio false).continuousAt.eventually (lt_mem_nhds Lower.result),
    hh.continuousAt.eventually (gt_mem_nhds Shifted.result),
    ((HK 1).continuous_ratio false).continuousAt.eventually (gt_mem_nhds Cut.result),
    ((H 3).continuous_ratio false).continuousAt.eventually (gt_mem_nhds result3),
    ((H 4).continuous_ratio false).continuousAt.eventually (gt_mem_nhds result4)]
    with σ h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

end PositiveUnits.Physical
