module

public import PositiveUnits.DyadicIndices
public import PositiveUnits.RealTower

/-!
# A mixed tower with a fixed field in each large dyadic degree

Preserve the same detector and conjugation used by the selective
tower. At a finite stage the selected degree is the index of the
image of a subgroup that need not be normal. The interpolation lemma
controls this index, even though the ambient degrees may be larger.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Subgroup
open scoped Classical

namespace PositiveUnits.Dyadic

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

theorem selected_index (U : OpenNormalSubgroup (Base.Γ B))
    (hu : C.q.toMonoidHom.ker ≤ (U : Subgroup (Base.Γ B))) :
    ((Selective.sub C a).map (Groups.Layer.ofCut C.q C.onto U hu).toMonoidHom).index =
      ((Selective.sub C a).comap C.q.toMonoidHom ⊔ (U : Subgroup (Base.Γ B))).index := by
  have hs : Function.Surjective C.q.toMonoidHom := C.onto
  have hm : (Groups.Layer.ofCut C.q C.onto U hu).toMonoidHom.comp C.q.toMonoidHom =
      QuotientGroup.mk' (U : Subgroup (Base.Γ B)) := by
    ext x
    exact Groups.Layer.ofCut_apply C.q C.onto U hu x
  rw [← project_index,← hm,← Subgroup.map_map,
    Subgroup.map_comap_eq_self_of_surjective hs]

theorem stages (hi : Infinite (Cut R.A L ⧸ Selective.sub C a)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∃ s : Stage R, Module.finrank B (selectedField s a) = 2^k := by
  let K := C.q.toMonoidHom.ker
  let T := ((detector C.h C.hn).projection.comp C.q.toMonoidHom).ker
  let E := (Selective.sub C a).comap C.q.toMonoidHom
  let σ := D.σ.toMulEquiv.toMonoidHom
  have large (n : ℕ) : ∃ W, Valid K T σ W ∧ n ≤ (E ⊔ (W : Subgroup (Base.Γ B))).index := by
    obtain ⟨W,hw,hs,hv,hn⟩ := large_layer C.h C.hn C.q C.onto D.σ D.σ_sq (R.stable C)
      (shift C a) hi n
    exact ⟨W,⟨hw,hs,hv⟩,hn.trans_eq (selected_index C a W hw)⟩
  obtain ⟨N,hN⟩ := all_indices K T E σ D.σ_sq
    (fun W h => Groups.Layer.hp C.q C.onto W h.low) large
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨W,hw,he⟩ := hN k hk
  let s : Stage R := ⟨P,L,C,W,hw.low,hw.stable,hw.high⟩
  exact ⟨s,(degree s a).trans ((selected_index C a W hw.low).trans he)⟩

private theorem fixed_degree (s : Selective.Sequence) (j n : ℕ)
    (hd : Module.finrank ℚ (s.K j) = 8 * 2^n) :
    Module.finrank ℚ (fixed s j) = 2^(n+2) := by
  have hf : Module.finrank ℚ (s.K j) = 2 * Module.finrank ℚ (fixed s j) :=
    GaloisConjugation.absoluteDegree_eq_two_mul _ _ (s.layer j).conj (layer_ne_one (s.layer j))
  rw [pow_add]
  omega

theorem sequence_of_index (ha : Paired R a) (h₀ : DeepRow (R.r 0)) (h₂ : DeepRow (R.r 2))
    (hi : Infinite (Cut R.A L ⧸ Selective.sub C a)) :
    ∃ (s : Selective.Sequence) (m : ℕ), ∀ j : ℕ, Module.finrank ℚ (fixed s j) = 2^(m+j) := by
  obtain ⟨N,hN⟩ := stages C a hi
  let k := fun j : ℕ => N + 19 + j
  choose t ht using fun j : ℕ => hN (k j) (by unfold k; omega)
  have hs (j : ℕ) : 2^19 ≤ Module.finrank B (selectedField (t j) a) := by
    rw [ht]
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  have he (j : ℕ) : Module.finrank ℚ (selectedField (t j) a) = 8*2^(k j) := by
    rw [← Module.finrank_mul_finrank ℚ B (selectedField (t j) a),D.degree,ht]
  have hg : Tendsto (fun j => Module.finrank ℚ (selectedField (t j) a)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => n) _ tendsto_id
    intro j
    rw [he]
    have h := Nat.lt_two_pow_self (n:=k j)
    unfold k at *
    omega
  let s : Selective.Sequence := ⟨fun j => selectedField (t j) a,
    fun j => selectedEmb (t j) a,fun j => selectedConj (t j) a ha,hg,
    fun j => output (t j) a ha h₀ h₂ (hs j)⟩
  refine ⟨s, N + 21,fun j => ?_⟩
  rw [show N+21+j = k j+2 by unfold k; omega]
  exact fixed_degree s j (k j) (he j)

theorem sequence :
    ∃ (s : Selective.Sequence) (m : ℕ), ∀ j : ℕ, Module.finrank ℚ (fixed s j) = 2^(m+j) := by
  obtain ⟨B,hB,hN,D,_⟩ := Base.exists_data
  obtain ⟨R,ht,h₀,h₂⟩ := Depth.exists_rows D
  obtain ⟨a,ha⟩ := paired_of_twin ht
  obtain ⟨P,L,⟨C⟩⟩ := R.realized
  exact sequence_of_index C a ha h₀ h₂ (Selective.infinite C.h C.hn (shift C a))

end PositiveUnits.Dyadic
