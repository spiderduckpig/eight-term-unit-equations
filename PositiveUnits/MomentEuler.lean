module

public import PositiveUnits.MomentMellin
public import PositiveUnits.Euler

/-!
# Absorbing the shifted term before letting the local exponents grow

The shift bound on the archimedean factor suffices for every finite
box, because each ideal norm is at least one.
-/
@[expose] public section
noncomputable section
open NumberField NumberField.Units NumberField.InfinitePlace
open DedekindResidue UnitDistance.NumberFieldAnalysis Filter Topology
open scoped Classical nonZeroDivisors Real
namespace PositiveUnits.Moment
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {S : Type} [Fintype S] (P : S → Place F)

theorem finite_estimate {I : Type} [Fintype I] (e : I → S → ℕ)
    (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : 1 ≤ R) (hn : ¬Many 8 (rank F + Fintype.card S + 1) (R^8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16)
    (hshift : 8 * scaled F (σ+1/256) ≤ scaled F σ) :
    scaled F σ * orderSum P e σ ≤
      32 * amplify F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  have hb := mul_le_mul hshift (orderSum_anti P e (by linarith : σ ≤ σ+1/256))
    (orderSum_nn P e _) (scaled_pos F hs).le
  linarith only [hb, scaled_estimate P e w hp he hR hn hs ht hst]

theorem euler_bound (w : RealPlace F) (hp : Function.Injective P)
    {R : ℝ} (hR : 1 ≤ R) (hn : ¬Many 8 (rank F + Fintype.card S + 1) (R ^ 8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16)
    (hshift : 8 * scaled F (σ+1/256) ≤ scaled F σ) :
    scaled F σ * euler P σ ≤
      32 * amplify F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  refine le_of_tendsto ((tendsto_box P hs).const_mul _) (.of_forall fun N => ?_)
  rw [box_expansion]
  exact finite_estimate P cut w hp (cut_inj N) hR hn hs ht hst hshift

end PositiveUnits.Moment
