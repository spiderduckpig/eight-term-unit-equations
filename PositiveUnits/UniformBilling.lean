module

public import PositiveUnits.UniformRate

/-!
# The exact cost of keeping the first k places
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

open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics
open Independent

variable {F : Type} [Field F] [NumberField F]


variable {σ l b a : ℝ} {u : Finset (pool F)}

private theorem bill (hu : Ranked u) (hs : 0 < σ) (hk : 0.287*deg F ≤ u.card)
    (he : a * deg F = u.card)
    (h : ∀ t : ℝ, 0 ≤ t → (u.card = Fintype.card (pool F) → t = 0) →
      net σ + b ≤ a*t + sumAt F (excess σ t) -
        log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re / deg F) :
    (net σ + b)*deg F ≤ log (euler (marked u) σ) -
        log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re := by
  have hpos : 0 < (u.card : ℝ) := (mul_pos (by norm_num) (deg_pos F)).trans_le hk
  obtain ⟨t,ht,hall,hsum⟩ := hu.threshold hs (Nat.cast_pos.mp hpos)
  rw [log_marked u hs,hsum,← he]
  have hh := mul_le_mul_of_nonneg_right (h t ht hall) (deg_pos F).le
  rw [sub_mul,div_mul_cancel₀ _ (deg_pos F).ne',add_mul (a*t),mul_right_comm a] at hh
  exact hh

theorem broad (p : Profile F) (v : Input σ) (hd : 1000000000 ≤ deg F)
    (hz : Budget F (2*(σ+7/16))) (hu : Ranked u) (hk : 0.287*deg F ≤ u.card)
    (hb : baseDensity ≤ b) (hbd : b ≤ density F)
    (hc : u.card = Fintype.card (pool F) ∨ (b + 0.3811/2) * deg F ≤ u.card)
    (hl : 0.018 ≤ l) (hr : l ≤ 0.053205 + (b-baseDensity)*0.1) :
    ManyFull (rank F + u.card + 1) (exp (l * deg F)^8) := by
  have hs : 0 < σ := by linarith only [v.old.lo]
  refine count p v hd hu hk (bill hu hs hk (div_mul_cancel₀ _ (deg_pos F).ne') ?_) hl hr
  intro t ht hall
  refine broad_payment p v.old.fees hs v.old.hi v.afford
    (by linarith only [v.old.lo]) hz ht hb hbd ?_
  exact hc.imp hall ((le_div_iff₀ (deg_pos F)).mpr)

theorem narrow (p : Profile F) (v : Input σ) (hd : 1000000000 ≤ deg F)
    (hz : Budget F (2*(σ+7/16))) (hu : Ranked u)
    (he : a * deg F = u.card) (hbd : density F ≤ 0.365)
    (ha : 0.287 ≤ a) (ha' : a ≤ baseDensity)
    (hl : 0.018 ≤ l) (hr : l ≤ 0.053205 - lossRate a) :
    ManyFull (rank F + u.card + 1) (exp (l * deg F)^8) := by
  have hs : 0 < σ := by linarith only [v.old.lo]
  have hk := (mul_le_mul_of_nonneg_right ha (deg_pos F).le).trans_eq he
  rw [sub_eq_add_neg] at hr
  refine count p v hd hu hk (bill hu hs hk he ?_) hl hr
  intro t _ _
  rw [← sub_eq_add_neg]
  exact narrow_payment p v.old.fees hs (by linarith only [v.old.lo]) hz hbd ha ha'

end PositiveUnits.Uniform
