module

public import PositiveUnits.PhysicalFactor
public import PositiveUnits.PhysicalLocal

/-!
# Mellin coefficients for the two physical mixtures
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

theorem ratio_HK {n : ℕ} [NeZero n] (σ : ℝ) :
    (HK n).ratio false σ = (∑ i : Digit n, ∑ j : Digit 15,
      ((H n).p false i * localWeight false j) * (HK n).base false (i,j)^((2:ℝ)*σ)) /
        localMass 15 false := by
  rw [Blend.ratio,Fintype.sum_prod_type]
  simp only [Bool.false_eq_true,ite_false,Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change ((H n).p false i * prob false j) * _ = _
  rw [prob,← mul_div_assoc,div_mul_eq_mul_div]

private theorem totalH (n : ℕ) [NeZero n] (b : Bool) :
    ∑ i, (H n).p b i = 1 := by
  have h := localH_pow b 0 n
  simpa [localH,Blend.eval] using h

theorem ratio_real {n : ℕ} [NeZero n] (σ : ℝ) :
    (H n).ratio true σ = (4/(n:ℝ))^σ := by
  have hb (i : Digit n) : (H n).base true i = 4/(n:ℝ) := by
    have : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    simp [Blend.base,H,slow,fast]
    field_simp
    ring
  simp only [Blend.ratio,hb,ite_true,one_mul,← Finset.sum_mul,totalH]

theorem ratio_HK_real {n : ℕ} [NeZero n] (σ : ℝ) :
    (HK n).ratio true σ = (4/((n:ℝ)+2))^σ := by
  have hb (i : Digit n × Digit 15) : (HK n).base true i = 4/((n:ℝ)+2) := by
    simp [Blend.base,H,K,HK,Blend.times,slow,fast,rate,frequency,spacing]
    field_simp
    ring
  have hp : ∑ i, (HK n).p true i = 1 := by
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ j : Digit 15, (H n).p true i * prob true j) = 1
    simp only [← Finset.mul_sum,prob_sum,mul_one,totalH]
  simp only [Blend.ratio,hb,ite_true,one_mul,← Finset.sum_mul,hp]

theorem ratio_real_four (σ : ℝ) : (H 4).ratio true σ = 1 := by
  rw [ratio_real]
  norm_num

theorem ratio_real_two (σ : ℝ) : (HK 2).ratio true σ = 1 := by
  rw [ratio_HK_real]
  norm_num


end PositiveUnits.Physical
