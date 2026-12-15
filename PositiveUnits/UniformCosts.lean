module

public import PositiveUnits.UniformPrices

/-!
# The common Mellin gain and costs of three error terms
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

open Physical (Blend)

variable {σ : ℝ} {F : Type} [Field F] [NumberField F]

def common (F : Type) [Field F] [NumberField F] := exp (0.170772 * deg F)

theorem common_pos (F : Type) [Field F] [NumberField F] : 0 < common F := exp_pos _

theorem main_correction (p : Profile F) (q : Prices σ) :
    common F ≤ HK.correction F σ := by
  rw [common,← Real.le_log_iff_exp_le (HK.correction_pos _ _),Blend.correction_log,HK_real]
  have hh : -1 ≤ log (998768/1000000) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 998768/1000000)
    norm_num at h ⊢
    linarith
  linarith only [p.complex,deg_eq F,deg_pos F,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (nrRealPlaces F)),
    mul_le_mul_of_nonneg_left q.main (Nat.cast_nonneg (α:=ℝ) (nrComplexPlaces F))]

theorem square_correction (F : Type) [Field F] [NumberField F] (q : Prices σ) :
    HH.correction F σ ≤ common F := by
  rw [common,← Real.log_le_iff_le_exp (HH.correction_pos _ _),Blend.correction_log,deg_eq]
  have h := log_nonpos (HH.ratio_pos true σ).le (HH_real σ)
  linarith only [Nat.cast_nonneg (α:=ℝ) (nrComplexPlaces F),
    Nat.cast_nonneg (α:=ℝ) (nrRealPlaces F),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (nrRealPlaces F)),
    mul_le_mul_of_nonneg_left q.square (Nat.cast_nonneg (α:=ℝ) (nrComplexPlaces F))]

theorem shift_correction (F : Type) [Field F] [NumberField F] (q : Prices σ) :
    log (HK.correction F (σ+1/256)) ≤ 0.1819 * deg F := by
  rw [Blend.correction_log,HK_real,deg_eq]
  have h : log (998768/1000000) ≤ 0 := log_nonpos (by norm_num) (by norm_num)
  linarith only [Nat.cast_nonneg (α:=ℝ) (nrRealPlaces F),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (nrRealPlaces F)),
    mul_le_mul_of_nonneg_left q.shifted (Nat.cast_nonneg (α:=ℝ) (nrComplexPlaces F))]

private theorem error_cost {ι : Type} [Fintype ι] [Nonempty ι] (A : Blend ι)
    (p : Profile F) (hd : 10000000 ≤ deg F) (hs : 0 < σ) (hσ : σ < 6251/100000)
    {r c : ℝ} (hu : A.ratio true σ ≤ (2:ℝ)^σ)
    (hv : log (A.ratio false σ) ≤ c) (hc : 0 ≤ c)
    (hr : c/2 + 0.00001 ≤ r+0.170772) :
    exp (-r*deg F) * A.correction F σ ≤ common F / 8 := by
  apply (Real.log_le_log_iff (mul_pos (exp_pos _) (A.correction_pos F σ))
    (div_pos (common_pos _) (by norm_num))).mp
  rw [log_mul (exp_pos _).ne' (A.correction_pos F σ).ne',log_exp,Blend.correction_log,
    log_div (common_pos F).ne' (by norm_num),common,log_exp]
  have hl := Real.log_le_log (A.ratio_pos _ _) hu
  rw [Real.log_rpow (by norm_num)] at hl
  have h1 : log (A.ratio true σ) ≤ 1 := by
    linarith only [hl,hσ,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 2)) hs.le]
  have he := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (nrRealPlaces F))
  have hf := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (nrComplexPlaces F))
  have h2 : (nrComplexPlaces F:ℝ) ≤ deg F / 2 := by
    linarith only [deg_eq F,Nat.cast_nonneg (α:=ℝ) (nrRealPlaces F)]
  linarith only [he,hf,mul_le_mul_of_nonneg_right h2 hc,hd,p.complex,deg_eq F,
    mul_le_mul_of_nonneg_right hr (deg_pos F).le,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

theorem below_cost (p : Profile F) (q : Prices σ) (hd : 10000000 ≤ deg F)
    (hs : 0 < σ) (hσ : σ < 6251/100000) :
    gate (Module.finrank ℚ F) * K.correction F σ ≤ common F / 8 :=
  error_cost K p hd hs hσ (r:=14/100) (K_real σ).le q.below (by norm_num) (by norm_num)

theorem above_cost (p : Profile F) (q : Prices σ) (hd : 10000000 ≤ deg F)
    (hs : 0 < σ) (hσ : σ < 6251/100000) :
    delta (Module.finrank ℚ F) * H.correction F σ ≤ common F / 8 :=
  error_cost H p hd hs hσ (r:=66/1000) (H_real σ) q.above (by norm_num) (by norm_num)

end PositiveUnits.Uniform
