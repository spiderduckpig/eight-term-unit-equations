module

public import PositiveUnits.MixRate

/-!
# Prime windows and constants for the two comparisons

A direct bound with σ < 0.06251 suffices to pay each marked prime in
both windows. Each logarithmic inequality uses the rational log bounds.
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
open UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics

namespace PositiveUnits.Mix


def shortCut : Cutoff := ⟨68719476736, by decide⟩

theorem price_window (W : Cutoff) {m : ℕ} {a l σ : ℝ} (hs : 0 < σ)
    (hσ : σ < 6251/100000) (hW : W.bound = 2^m) (ha : 0 < a)
    (ht : 2*(6251/100000)*m*log 2 ≤ log a) (hl : l ≤ log (1+1/a)) :
    Affordable W l σ := by
  intro q hq hw
  have hq0 : (0:ℝ) < q := by positivity
  have he : (q:ℝ) ≤ 2^m := by
    rw [hW] at hw
    exact_mod_cast hw.le
  have hx : 1/a ≤ PositiveUnits.ratio σ q := by
    have hp := Real.log_le_log hq0 he
    rw [log_pow] at hp
    apply (Real.log_le_log_iff (by positivity) (ratio_bounds hs hq).1).mp
    rw [log_div one_ne_zero ha.ne',log_one,PositiveUnits.ratio,log_rpow hq0]
    linarith only [ht, mul_le_mul_of_nonneg_left hp hs.le,
      mul_le_mul_of_nonneg_right hσ.le
        (mul_nonneg (Nat.cast_nonneg m) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))]
  exact hl.trans (Real.log_le_log (by positivity) (add_le_add le_rfl hx))

theorem affordable {σ : ℝ} (hs : 0 < σ) (hσ : σ < 6251/100000) :
    Affordable basicCut 0.05926 σ := by
  refine price_window basicCut hs hσ (m := 24) (by decide) (a := 9) (by norm_num) ?_ ?_
  · have h := log_ge_of_le_logLo (y := 9) (lo := 219/100) (by norm_num) (by decide +kernel)
    push_cast at h ⊢
    linarith only [h, Witness.Bounds.log_two_bounds.2]
  · have h := log_ge_of_le_logLo (y := 10/9) (lo := 6/100) (by norm_num) (by decide +kernel)
    push_cast at h
    rw [show (1:ℝ)+1/9 = 10/9 by norm_num]
    linarith

theorem affordable_short {σ : ℝ} (hs : 0 < σ) (hσ : σ < 6251/100000) :
    Affordable shortCut 0.04233 σ := by
  refine price_window shortCut hs hσ (m := 36) (by decide) (a := 23) (by norm_num) ?_ ?_
  · have h := log_ge_of_le_logLo (y := 23) (lo := 313/100) (by norm_num) (by decide +kernel)
    push_cast at h ⊢
    linarith only [h, Witness.Bounds.log_two_bounds.2]
  · have h := log_ge_of_le_logLo (y := 24/23) (lo := 4233/100000)
      (by norm_num) (by decide +kernel)
    push_cast at h
    rw [show (1:ℝ)+1/23 = 24/23 by norm_num]
    linarith

theorem base_log : log ((16065:ℝ)/10000) ≤ 8*0.05926 := by
  have h := log_le_of_logHi_le (y := 16065/10000) (hi := 47408/100000)
    (by norm_num) (by decide +kernel)
  push_cast at h
  linarith

theorem short_log : log ((1403:ℝ)/1000) ≤ 8*0.04233 := by
  have h := log_le_of_logHi_le (y := 1403/1000) (hi := 33864/100000)
    (by norm_num) (by decide +kernel)
  push_cast at h
  linarith

end PositiveUnits.Mix
