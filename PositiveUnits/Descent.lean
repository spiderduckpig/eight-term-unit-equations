module

public import PositiveUnits.RealTower
public import PositiveUnits.Split
public import PositiveUnits.Rate

/-!
# Descending the finite prime counts to a field with a real place

All four chosen prime fibres upstairs move under physical conjugation.
Contracting them gives lower bounds downstairs. Other primes of small
norm are allowed.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open NumberField IsDedekindDomain
open UnitDistance UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower
open UnitDistance.RelativeIdealCosets
open scoped Classical
namespace PositiveUnits

variable {K : Type} [Field K] [NumberField K] {φ : K →+* ℂ} {c : Gal(K/ℚ)}
  (h : Selective.Output K φ c)
include h

private theorem layer_moved (i : Fin 4) (P : PrimeNormFiber K (Witness.primeNorm i)) :
    conjugateIdeal (Sqrt241.GaloisConjugation.fixedAutomorphism c) P.val.asIdeal ≠
      P.val.asIdeal := by
  obtain ⟨x,j,r,b,hx,hj,hr,hb⟩ := h.roots
  exact Witness.moves φ c h.conj x j r b hx hj hr hb i P

theorem layer_lower (i : Fin 4) :
    baseWeight i ≤ normalizedPrimeNormCount (GaloisConjugation.fixedField K c)
      (Witness.primeNorm i) := by
  let _ : Algebra.IsQuadraticExtension (GaloisConjugation.fixedField K c) K :=
    ⟨GaloisConjugation.relativeDegree_eq_two φ c h.conj (layer_ne_one h)⟩
  have hw : baseWeight i ≤ (![1/32,1/16,1/4,321/2097152] : Fin 4 → ℝ) i := by
    fin_cases i <;> norm_num [baseWeight]
  exact hw.trans ((h.lower i).trans
    (normalized_split (Sqrt241.GaloisConjugation.fixedAutomorphism c) (layer_moved h i)))

theorem layer_profile : Profile (GaloisConjugation.fixedField K c) := by
  let F := GaloisConjugation.fixedField K c
  refine ⟨GaloisConjugation.nrRealPlaces_pos φ c h.conj, ?_, layer_disc h, layer_lower h⟩
  have hs := h.sig
  rw [RelativeUnits.signatureRatio] at hs
  have hs' := (le_div_iff₀ (deg_pos F)).mp hs
  exact (mul_le_mul_of_nonneg_right (by norm_num) (deg_pos F).le).trans hs'

end PositiveUnits
