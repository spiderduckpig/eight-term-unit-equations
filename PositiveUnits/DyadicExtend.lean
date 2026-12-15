module

public import PositiveUnits.IndependentTarget

/-!
# Extending the rank while preserving the same field and solutions

The span of the old logarithms lies in the field logarithms. The field
cover theorem extends it using positive rationals as needed.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset Real Submodule
open scoped Classical
namespace PositiveUnits.Dyadic

theorem extend {k m r : ℕ} {P : (Fin k → ℝ) → Prop} {B : ℝ}
    (h : ManyWith P m B) (hr : m ≤ r) : ManyWith P r B := by
  obtain ⟨K,hK,b,_,hf,T,hT,ht⟩ := h
  have hc : (univ.image b).card ≤ r := card_image_le.trans (by simpa using hr)
  obtain ⟨c,hi,hl,hcov⟩ := field_cover K (univ.image b) hc
  have hs : span ℤ (Set.range b) ≤ fieldLogs K := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hf i
  have hb' : span ℤ (Set.range b) ≤ span ℤ (Set.range c) := by
    simpa only [coe_image,coe_univ,Set.image_univ,inf_of_le_left hs] using hcov
  refine ⟨K,hK.mono hr,c,hi,hl,T,hT,?_⟩
  intro x hx
  obtain ⟨he,hp,hx'⟩ := ht x hx
  exact ⟨he,fun i => ⟨(hp i).1,hb' (hp i).2⟩,hx'⟩

end PositiveUnits.Dyadic
