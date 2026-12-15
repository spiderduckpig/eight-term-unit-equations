module

public import PositiveUnits.DyadicFields
public import PositiveUnits.UniformPair

/-!
# Embedding the two selected fields

Both stages use one presentation, detector and image of the
selecting subgroup. This realizes a ring homomorphism between the
actual fixed fields after passing to complex conjugation.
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

abbrev Admissible (U : OpenNormalSubgroup (Base.Γ B)) :=
  Valid C.q.toMonoidHom.ker ((detector C.h C.hn).projection.comp C.q.toMonoidHom).ker
    D.σ.toMulEquiv.toMonoidHom U

variable {C a} {U V : OpenNormalSubgroup (Base.Γ B)}
    (hu : Admissible C U) (hv : Admissible C V)

abbrev atCut : Stage R := ⟨P,L,C,U,hu.low,hu.stable,hu.high⟩

theorem action_val (s : Stage R) (g : Base.Γ B) (x : s.K) :
    (action s g x : Base.Omega B) = g x := Base.stageHom_apply s.U g x

def selectedLift (a : Base.Γ B) (h : (U : Subgroup (Base.Γ B)) ≤ (V : Subgroup (Base.Γ B))) :
    selectedField (atCut hv) a →+* selectedField (atCut hu) a where
  toFun x := by
    let y := (x : (atCut hv).K)
    have hy : (y : Base.Omega B) ∈ (atCut hu).K := by
      apply (IntermediateField.mem_fixedField_iff _ _).mpr
      exact fun g hg => (IntermediateField.mem_fixedField_iff _ _).mp y.property g (h hg)
    let z : (atCut hu).K := ⟨y,hy⟩
    refine ⟨z,?_⟩
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨g,rfl⟩ := C.onto w
    have hf : proj (atCut hv) ((atCut hv).C.q g) y = y :=
      (IntermediateField.mem_fixedField_iff _ _).mp x.property _
        (show proj (atCut hv) ((atCut hv).C.q g) ∈ finiteSub (atCut hv) a from ⟨_,hw,rfl⟩)
    change proj (atCut hu) ((atCut hu).C.q g) z = z
    rw [proj_q] at hf ⊢
    apply Subtype.ext
    rw [action_val]
    exact (action_val (atCut hv) g y).symm.trans
      (congrArg (fun w : (atCut hv).K => (w : Base.Omega B)) hf)
  map_one' := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)
  map_zero' := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)

private theorem fixed_of_generator {K : Type} [Field K] [NumberField K]
    (c : Gal(K/ℚ)) (x : K) (hx : c x = x) : x ∈ GaloisConjugation.fixedField K c := by
  have h : Subgroup.zpowers c ≤ MulAction.stabilizer Gal(K/ℚ) x :=
    Subgroup.zpowers_le.mpr (show c ∈ MulAction.stabilizer Gal(K/ℚ) x from hx)
  exact (IntermediateField.mem_fixedField_iff _ _).mpr fun _ hg => h hg

abbrev realAt (s : Stage R) (ha : Paired R a) :=
  GaloisConjugation.fixedField (selectedField s a) (selectedConj s a ha)

theorem fixedLift (ha : Paired R a)
    (h : (U : Subgroup (Base.Γ B)) ≤ (V : Subgroup (Base.Γ B))) :
    Nonempty (realAt (atCut hv) ha →+* realAt (atCut hu) ha) := by
  let f := selectedLift hu hv a h
  have hf (x : realAt (atCut hv) ha) :
      f x ∈ realAt (atCut hu) ha := by
    have he := GaloisConjugation.generator_fixes (selectedConj (atCut hv) a ha) x
    apply fixed_of_generator
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : selectedField (atCut hv) a => (t.val : Base.Omega B)) he
  exact ⟨{
    toFun := fun x => ⟨f x,hf x⟩
    map_one' := Subtype.ext (map_one f)
    map_mul' := fun x y => Subtype.ext (map_mul f x.val y.val)
    map_zero' := Subtype.ext (map_zero f)
    map_add' := fun x y => Subtype.ext (map_add f x.val y.val) }⟩

end PositiveUnits.Uniform
