module

public import PositiveUnits.UniformLift

/-!
# Adjacent dyadic fields with an inclusion in every pair

A different pair may be used at each step of the sequence.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
open Subgroup
open scoped Classical

namespace PositiveUnits.Uniform
open PositiveUnits.Dyadic

open NumberField UnitDistance UnitDistance.MixedTower
open UnitDistance.MixedTower.Selective
open UnitDistance.MixedTower.Interface UnitDistance.MixedTower.Groups
open UnitDistance.MixedTower.Selective.Depth
open Filter
open scoped Interface.Stage

attribute [local instance] Base.stage_finite Base.stage_galois

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D}
  {P : Relations.Presentation D} {L : Groups.Lifts}
  (C : Relations.Covers P R.A L R.a) (a : Base.Γ B)

theorem adjacent_stages (ha : Paired R a) (hi : Infinite (Cut R.A L ⧸ Selective.sub C a)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∃ s t : Stage R,
      Module.finrank B (selectedField s a) = 2^k ∧
      Module.finrank B (selectedField t a) = 2^(k+1) ∧
      Nonempty (realAt s ha →+* realAt t ha) := by
  let K := C.q.toMonoidHom.ker
  let T := ((detector C.h C.hn).projection.comp C.q.toMonoidHom).ker
  let E := (Selective.sub C a).comap C.q.toMonoidHom
  let σ := D.σ.toMulEquiv.toMonoidHom
  have large (n : ℕ) : ∃ W, Valid K T σ W ∧ n ≤ (E ⊔ (W : Subgroup (Base.Γ B))).index := by
    obtain ⟨W,hw,hs,hv,hn⟩ := large_layer C.h C.hn C.q C.onto D.σ D.σ_sq (R.stable C)
      (shift C a) hi n
    exact ⟨W,⟨hw,hs,hv⟩,hn.trans_eq (selected_index C a W hw)⟩
  obtain ⟨N,hN⟩ := adjacent_indices K T E σ D.σ_sq
    (fun W h => Groups.Layer.hp C.q C.onto W h.low) large
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨U,V,hu,hv,hle,he,hf⟩ := hN k hk
  have hU : Admissible C U := hu
  have hV : Admissible C V := hv
  exact ⟨atCut hV,atCut hU,
    (degree (atCut hV) a).trans ((selected_index C a V hv.low).trans hf),
    (degree (atCut hU) a).trans ((selected_index C a U hu.low).trans he),
    fixedLift hU hV ha hle⟩

private theorem fixed_degree (s : Selective.Sequence) (j n : ℕ)
    (hd : Module.finrank ℚ (s.K j) = 8 * 2^n) :
    Module.finrank ℚ (fixed s j) = 2^(n+2) := by
  have hf : Module.finrank ℚ (s.K j) = 2 * Module.finrank ℚ (fixed s j) :=
    GaloisConjugation.absoluteDegree_eq_two_mul _ _ (s.layer j).conj (layer_ne_one (s.layer j))
  rw [pow_add]
  omega

private theorem packageStages (ha : Paired R a) (h₀ : DeepRow (R.r 0)) (h₂ : DeepRow (R.r 2))
    (t : ℕ → Stage R) (k : ℕ) (hk : 19 ≤ k)
    (ht : ∀ j : ℕ, Module.finrank B (selectedField (t j) a) = 2^(k+j)) :
    ∃ s : Selective.Sequence,
      (∀ j : ℕ, Module.finrank ℚ (fixed s j) = 2^(k+2+j)) ∧
      ∀ j, Nonempty (fixed s j ≃+* realAt (t j) ha) := by
  have hs (j : ℕ) : 2^19 ≤ Module.finrank B (selectedField (t j) a) := by
    rw [ht]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he (j : ℕ) : Module.finrank ℚ (selectedField (t j) a) = 8*2^(k+j) := by
    rw [← Module.finrank_mul_finrank ℚ B (selectedField (t j) a),D.degree,ht]
  have hg : Tendsto (fun j => Module.finrank ℚ (selectedField (t j) a)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => n) _ tendsto_id
    intro j
    rw [he]
    have h := Nat.lt_two_pow_self (n:=k+j)
    omega
  let s : Selective.Sequence := ⟨fun j => selectedField (t j) a,
    fun j => selectedEmb (t j) a,fun j => selectedConj (t j) a ha,hg,
    fun j => output (t j) a ha h₀ h₂ (hs j)⟩
  refine ⟨s,?_,fun _ => ⟨RingEquiv.refl _⟩⟩
  intro j
  rw [show k+2+j = k+j+2 by omega]
  exact fixed_degree s j (k+j) (he j)

def Adjacent (s t : Selective.Sequence) (m : ℕ) : Prop :=
  (∀ j, Module.finrank ℚ (fixed s j) = 2^(m+j)) ∧
  (∀ j, Module.finrank ℚ (fixed t j) = 2^(m+j+1)) ∧
  ∀ j, Nonempty (fixed s j →+* fixed t j)

theorem adjacent_of_index (ha : Paired R a) (h₀ : DeepRow (R.r 0)) (h₂ : DeepRow (R.r 2))
    (hi : Infinite (Cut R.A L ⧸ Selective.sub C a)) :
    ∃ s t m, Adjacent s t m := by
  obtain ⟨N,hN⟩ := adjacent_stages C a ha hi
  choose u v h using fun j : ℕ => hN (N+19+j) (by omega)
  obtain ⟨s,hs,es⟩ := packageStages a ha h₀ h₂ u (N+19) (by omega) (fun j => (h j).1)
  obtain ⟨t,ht,et⟩ := packageStages a ha h₀ h₂ v (N+19+1) (by omega) (fun j => by
    rw [show N+19+1+j = N+19+j+1 by omega]
    exact (h j).2.1)
  refine ⟨s,t,N+19+2,hs,fun j => ?_,fun j => ?_⟩
  · rw [ht,show N+19+1+2+j = N+19+2+j+1 by omega]
  · obtain ⟨f⟩ := es j
    obtain ⟨g⟩ := et j
    obtain ⟨i⟩ := (h j).2.2
    exact ⟨g.symm.toRingHom.comp (i.comp f.toRingHom)⟩

theorem pairs : ∃ s t m, Adjacent s t m := by
  obtain ⟨B,hB,hN,D,_⟩ := Base.exists_data
  obtain ⟨R,ht,h₀,h₂⟩ := Depth.exists_rows D
  obtain ⟨a,ha⟩ := paired_of_twin ht
  obtain ⟨P,L,⟨C⟩⟩ := R.realized
  exact adjacent_of_index C a ha h₀ h₂ (Selective.infinite C.h C.hn (shift C a))

end PositiveUnits.Uniform
