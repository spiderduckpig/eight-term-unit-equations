module

public import PositiveUnits.MixMellin
public import PositiveUnits.GoodEuler

/-!
# Passing from finite exponents to the Euler product

At most a quarter of the original integral is used for each of the
three errors. The remaining quarter gives the comparison with factor 128.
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
open UnitDistance.NumberFieldAnalysis

namespace PositiveUnits.Mix

open Moment Independent

variable {F : Type} [Field F] [NumberField F] {S : Type} [Fintype S] (P : S → Place F)

theorem finite_estimate {I : Type} [Fintype I] (e : I → S → ℕ)
    (p : Profile F) (H : Bounds F) (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : Real.exp (305/1000 * Module.finrank ℚ F) ≤ budget F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R^8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16)
    (hcentral : 1 < ratio false σ)
    (hshift : 16 * (correction F (σ+1/256) * scaled F (σ+1/256)) ≤ scaled F σ)
    (hσ : σ < 6251/100000) (h2 : Real.log 2 ≤ 6932/10000) :
    scaled F σ * orderSum P e σ ≤
      128 * budget F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  have hb := mul_le_mul hshift (orderSum_anti P e (by linarith : σ ≤ σ+1/256))
    (orderSum_nn P e _) (scaled_pos F hs).le
  have hc : penalty F * half (Module.finrank ℚ F) ^ (-σ) ≤ 1/4 :=
    small_cost H.degree hσ h2
  have hn' := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (scaled_pos F hs).le (orderSum_nn P e σ))
  have hm := Mix.scaled_estimate P e p H w hp he hR hn hs ht hst
  have hl := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (scaled_pos F hs).le (correction_lower F hcentral)) (orderSum_nn P e σ)
  linarith only [hb, hn', hm, hl]

theorem euler_bound (p : Profile F) (H : Bounds F) (w : RealPlace F) (hp : Function.Injective P)
    {R : ℝ} (hR : Real.exp (305/1000 * Module.finrank ℚ F) ≤ budget F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R ^ 8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16)
    (hcentral : 1 < ratio false σ)
    (hshift : 16 * (correction F (σ+1/256) * scaled F (σ+1/256)) ≤ scaled F σ)
    (hσ : σ < 6251/100000) (h2 : Real.log 2 ≤ 6932/10000) :
    scaled F σ * euler P σ ≤
      128 * budget F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  refine le_of_tendsto ((tendsto_box P hs).const_mul _) (.of_forall fun N => ?_)
  rw [box_expansion]
  exact Mix.finite_estimate P cut p H w hp (cut_inj N) hR hn hs ht hst hcentral hshift hσ h2


end PositiveUnits.Mix
