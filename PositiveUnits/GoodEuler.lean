module

public import PositiveUnits.GoodMellin
public import PositiveUnits.Euler

/-!
# Absorbing both errors and passing to the Euler product

Half the left side pays for large t and a quarter pays for the
second copy of the packet. The constant 64 is independent of d.
-/
@[expose] public section
noncomputable section
open NumberField NumberField.Units NumberField.InfinitePlace
open DedekindResidue UnitDistance.NumberFieldAnalysis Filter Topology
open scoped Classical nonZeroDivisors Real
namespace PositiveUnits.Independent
open Moment
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {S : Type} [Fintype S] (P : S → Place F)

theorem finite_estimate {I : Type} [Fintype I] (e : I → S → ℕ)
    (H : Bounds F) (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : Real.exp (305/1000 * Module.finrank ℚ F) ≤ cost F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R^8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16)
    (hshift : 8 * scaled F (σ+1/256) ≤ scaled F σ)
    (hσ : σ < 6251/100000) (h2 : Real.log 2 ≤ 6932/10000) :
    scaled F σ * orderSum P e σ ≤
      256 * amplify F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  have hb := mul_le_mul hshift (orderSum_anti P e (by linarith : σ ≤ σ+1/256))
    (orderSum_nn P e _) (scaled_pos F hs).le
  have hc : penalty F * half (Module.finrank ℚ F) ^ (-σ) ≤ 1/4 :=
    small_cost H.degree hσ h2
  have hn' := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (scaled_pos F hs).le (orderSum_nn P e σ))
  have hm := Independent.scaled_estimate P e H w hp he hR hn hs ht hst
  unfold cost at hm
  linarith only [hb, hn', hm]

theorem euler_bound (H : Bounds F) (w : RealPlace F) (hp : Function.Injective P)
    {R : ℝ} (hR : Real.exp (305/1000 * Module.finrank ℚ F) ≤ cost F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R ^ 8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16)
    (hshift : 8 * scaled F (σ+1/256) ≤ scaled F σ)
    (hσ : σ < 6251/100000) (h2 : Real.log 2 ≤ 6932/10000) :
    scaled F σ * euler P σ ≤
      256 * amplify F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  refine le_of_tendsto ((tendsto_box P hs).const_mul _) (.of_forall fun N => ?_)
  rw [box_expansion]
  exact Independent.finite_estimate P cut H w hp (cut_inj N) hR hn hs ht hst hshift hσ h2

end PositiveUnits.Independent
