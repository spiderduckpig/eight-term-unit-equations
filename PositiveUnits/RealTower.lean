module

public import UnitDistance.MixedTower.Selective.Sequence
public import UnitDistance.MixedTower.Selective.Groups.Infinite
public import UnitDistance.MixedTower.Arithmetic.Conjugation
public import UnitDistance.GaloisConjugationFixedField
public import UnitDistance.MixedTower.Numerics.LogConstants

/-!
# Number fields of unbounded degree with an embedding in ℝ

The fixed field of the selected physical conjugation has the root discriminant
of the ambient field. This extraction uses neither the analytic comparison nor
the planar graph construction. It also applies to log-window sum–product sets.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Filter NumberField NumberField.ComplexEmbedding
open UnitDistance UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower
namespace PositiveUnits

theorem logRD_strict : MixedTower.Witness.logRD < Real.log (95807411/1000000) := by
  have h := Sqrt241.Numerics.log_ge_of_le_logLo (y := 95807411 / 1000000)
    (lo := 456234004 / 100000000) (by norm_num) (by decide +kernel)
  push_cast at h
  linarith [Witness.Bounds.logRD_bounds.2]

theorem logRD_lt_96 : MixedTower.Witness.logRD < Real.log 96 :=
  logRD_strict.trans (Real.log_lt_log (by norm_num) (by norm_num))

variable {K : Type} [Field K] [NumberField K] {φ : K →+* ℂ} {c : Gal(K/ℚ)}

theorem layer_ne_one (h : Selective.Output K φ c) : c ≠ 1 := by
  obtain ⟨_,i,_,_,_,hi,_,_⟩ := h.roots
  exact (isConj_ne_one_iff h.conj).mpr (no_real i hi φ)

theorem layer_unramified (h : Selective.Output K φ c) :
    FiniteUnramified (GaloisConjugation.fixedField K c) K := by
  obtain ⟨_,i,r,_,_,hi,hr,_⟩ := h.roots
  exact MixedTower.unramified φ c h.conj (layer_ne_one h) r i hr hi

theorem layer_disc (h : Selective.Output K φ c) :
    Real.log (rootDiscriminant (GaloisConjugation.fixedField K c)) ≤ MixedTower.Witness.logRD := by
  rw [← rootDiscriminant_eq_of_finiteUnramified _ K (layer_unramified h)]
  exact h.disc

abbrev fixed (s : Selective.Sequence) (j : ℕ) :=
  GaloisConjugation.fixedField (s.K j) (s.c j)

theorem fixed_growth (s : Selective.Sequence) :
    Tendsto (fun j => Module.finrank ℚ (fixed s j)) atTop atTop :=
  GaloisConjugation.fixedField_degree_tendsto s.K s.φ s.c
    (fun j => (s.layer j).conj) (fun j => layer_ne_one (s.layer j)) s.growth

theorem real_fields (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      N ≤ Module.finrank ℚ F ∧ Nonempty (F →+* ℝ) ∧
        0 < InfinitePlace.nrRealPlaces F ∧ rootDiscriminant F < 96 := by
  obtain ⟨s⟩ := Selective.sequence_of_infinite Selective.infinite
  obtain ⟨j,hj⟩ := (tendsto_atTop.mp (fixed_growth s) N).exists
  refine ⟨fixed s j, inferInstance, inferInstance, hj,
    ⟨GaloisConjugation.realEmbedding (s.φ j) (s.c j) (s.layer j).conj⟩,
    GaloisConjugation.nrRealPlaces_pos (s.φ j) (s.c j) (s.layer j).conj, ?_⟩
  exact (Real.log_lt_log_iff (rootDiscriminant_pos _) (by norm_num)).mp
    ((layer_disc (s.layer j)).trans_lt logRD_lt_96)

/-- The precise shape of the field input for the sum–product shell.
The absolute discriminant is a real absolute value. -/
theorem field_family {D : ℝ} (hD : 95807411/1000000 ≤ D) (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      Nonempty (F →+* ℝ) ∧ N ≤ Module.finrank ℚ F ∧
        Real.log |(discr F : ℝ)| ≤ (Module.finrank ℚ F : ℝ) * Real.log D := by
  obtain ⟨s⟩ := Selective.sequence_of_infinite Selective.infinite
  obtain ⟨j,hj⟩ := (tendsto_atTop.mp (fixed_growth s) N).exists
  let F := fixed s j
  refine ⟨F, inferInstance, inferInstance,
    ⟨GaloisConjugation.realEmbedding (s.φ j) (s.c j) (s.layer j).conj⟩, hj, ?_⟩
  have hh : Real.log (rootDiscriminant F) ≤ Real.log D :=
    (layer_disc (s.layer j)).trans (logRD_strict.le.trans (Real.log_le_log (by norm_num) hD))
  rw [rootDiscriminant, Real.log_rpow (absoluteDiscriminant_pos F),
    absoluteDiscriminant_eq_abs] at hh
  have hp : 0 < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [mul_comm]
  apply (div_le_iff₀ hp).mp
  rw [div_eq_mul_inv, mul_comm]
  convert hh using 1
  ring

end PositiveUnits
