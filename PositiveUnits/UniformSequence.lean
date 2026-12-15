module

public import PositiveUnits.UniformBilling
public import PositiveUnits.Line

/-!
# The full window gives base 1.6553 for an unbounded sequence of ranks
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

theorem full_log : log ((16553:ℝ)/10000) ≤ 0.504 := by
  have h := log_le_of_logHi_le (y:=16553/10000) (hi:=504/1000)
    (by norm_num) (by decide +kernel)
  push_cast at h
  linarith

theorem full (p : Profile F) {σ : ℝ} (v : Input σ) (hd : 1000000000 ≤ deg F)
    (hz : Budget F (2*(σ+7/16))) :
    ManyFull (slots F basicCut) (((16553:ℝ)/10000) ^ slots F basicCut) := by
  have hn : rank F + 1 = nrRealPlaces F + nrComplexPlaces F := by
    unfold rank
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    have := p.realPlace
    omega
  have hden := density_lb F p
  have he : (slots F basicCut:ℝ) = (nrRealPlaces F:ℝ) + nrComplexPlaces F + density F*deg F := by
    rw [slots,add_right_comm,hn,density_mul,Nat.cast_add,Nat.cast_add]
  have hs : deg F ≤ 2*(slots F basicCut:ℝ) := by
    unfold deg
    exact_mod_cast slots_ge F basicCut
  have hk : 0.287*deg F ≤ ((univ : Finset (pool F)).card:ℝ) := by
    rw [card_univ,← density_mul]
    exact mul_le_mul_of_nonneg_right ((by norm_num [baseDensity] : (0.287:ℝ) ≤ baseDensity).trans hden)
      (deg_pos F).le
  let l := 0.063 * (slots F basicCut : ℝ) / deg F
  have hel : l*deg F = 0.063 * (slots F basicCut : ℝ) := div_mul_cancel₀ _ (deg_pos F).ne'
  have hl : 0.018 ≤ l := (le_div_iff₀ (deg_pos F)).mpr (by linarith only [hs,hd])
  have hr : l ≤ 0.053205 + (density F-baseDensity)*0.1 := by
    refine (div_le_iff₀ (deg_pos F)).mpr ?_
    have h := mul_le_mul_of_nonneg_right hden (deg_pos F).le
    unfold baseDensity at h ⊢
    linarith only [he,h,p.complex,deg_eq F,deg_pos F]
  have ha := broad p v hd hz (ranked_all F) hk hden le_rfl (Or.inl card_univ) hl hr
  rw [card_univ] at ha
  refine ManyWith.mono ha ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow,log_exp,hel]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left full_log (Nat.cast_nonneg (α:=ℝ) (slots F basicCut))]

theorem full_ranks (N : ℕ) : ∃ r : ℕ, N ≤ r ∧ ManyFull r (((16553:ℝ)/10000)^r) := by
  obtain ⟨s⟩ := Selective.sequence_of_infinite Selective.infinite
  obtain ⟨σ,v⟩ := exists_input
  have hp (j : ℕ) : Profile (fixed s j) := layer_profile (s.layer j)
  have hz := budget_eventually (fun j => fixed s j) (fixed_growth s)
    (fun j => (hp j).disc) (fun j => online (fixed s j))
    (show 1 < 2*(σ+7/16) by linarith only [v.old.lo])
  obtain ⟨j,hj,hz'⟩ :=
    (((fixed_growth s).eventually (eventually_ge_atTop (2*N+1000000000))).and hz).exists
  have hd : 1000000000 ≤ deg (fixed s j) := by
    unfold deg
    exact_mod_cast (show 1000000000 ≤ Module.finrank ℚ (fixed s j) by omega)
  have := slots_ge (fixed s j) basicCut
  exact ⟨slots (fixed s j) basicCut, by omega, full (hp j) v hd hz'⟩

theorem sequence_eight (N : ℕ) :
    ∃ r : ℕ, N ≤ r ∧ Result r (((16553:ℝ)/10000)^r) (((1655:ℝ)/1000)^r) :=
  results (by norm_num) (by norm_num) full_ranks N

end PositiveUnits.Uniform
