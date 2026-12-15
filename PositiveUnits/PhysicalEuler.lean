module

public import PositiveUnits.PhysicalMellin
public import PositiveUnits.PhysicalCosts
public import PositiveUnits.GoodEuler

/-!
# From the two cutoffs to a single Euler comparison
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

open UnitDistance.NumberFieldAnalysis
open Moment Independent

variable {F : Type} [Field F] [NumberField F] {S : Type} [Fintype S] (P : S → Place F)

theorem finite_estimate {I : Type} [Fintype I] (e : I → S → ℕ)
    (p : Profile F) (hLayer : Bounds F) (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : Real.exp (314/1000 * Module.finrank ℚ F) ≤ budget F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R^8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16)
    (q : Prices σ)
    (hshift : 16 * ((HK 2).correction F (σ+1/256) * scaled F (σ+1/256)) ≤ scaled F σ)
    (hσ : σ < 6251/100000) :
    scaled F σ * orderSum P e σ ≤
      128 * budget F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  have hb := mul_le_mul hshift (orderSum_anti P e (by linarith : σ ≤ σ+1/256))
    (orderSum_nn P e _) (scaled_pos F hs).le
  have hc := mul_le_mul_of_nonneg_right (below_cost F q hLayer.degree hs hσ)
    (mul_nonneg (scaled_pos F hs).le (orderSum_nn P e σ))
  have hv := mul_le_mul_of_nonneg_right (above_cost F q hLayer.degree hs hσ)
    (mul_nonneg (scaled_pos F hs).le (orderSum_nn P e σ))
  have hw := mul_le_mul_of_nonneg_right (fourth_correction F q)
    (mul_nonneg (scaled_pos F hs).le (orderSum_nn P e σ))
  have hm := Physical.scaled_estimate P e p hLayer w hp he hR hn hs ht hst
  have hl := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (scaled_pos F hs).le (main_correction F q)) (orderSum_nn P e σ)
  linarith only [hb, hc, hv, hw, hm, hl]

theorem euler_bound (p : Profile F) (hLayer : Bounds F) (w : RealPlace F) (hp : Function.Injective P)
    {R : ℝ} (hR : Real.exp (314/1000 * Module.finrank ℚ F) ≤ budget F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R ^ 8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16)
    (q : Prices σ)
    (hshift : 16 * ((HK 2).correction F (σ+1/256) * scaled F (σ+1/256)) ≤ scaled F σ)
    (hσ : σ < 6251/100000) :
    scaled F σ * euler P σ ≤
      128 * budget F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  refine le_of_tendsto ((tendsto_box P hs).const_mul _) (.of_forall fun N => ?_)
  rw [box_expansion]
  exact Physical.finite_estimate P cut p hLayer w hp (cut_inj N) hR hn hs ht hst q hshift hσ

end PositiveUnits.Physical
