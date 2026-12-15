module

public import PositiveUnits.Target
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# From logarithmic coordinates to a group of exact rank

An isomorphism with the direct product of r copies of ℤ is included in
the conclusion. Elements of the group are units of the real field.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace PositiveUnits

variable {k r : ℕ} {B : ℝ}

def expLattice (b : Fin r → ℝ) : Multiplicative (Fin r → ℤ) →* ℝˣ where
  toFun z := Units.mk0 (Real.exp (Fintype.linearCombination ℤ b z.toAdd))
    (Real.exp_pos _).ne'
  map_one' := by
    apply Units.ext
    change Real.exp (Fintype.linearCombination ℤ b 0) = 1
    rw [map_zero, Real.exp_zero]
  map_mul' u v := by
    apply Units.ext
    change Real.exp (Fintype.linearCombination ℤ b (u.toAdd + v.toAdd)) =
      Real.exp (Fintype.linearCombination ℤ b u.toAdd) *
      Real.exp (Fintype.linearCombination ℤ b v.toAdd)
    rw [map_add, Real.exp_add]

theorem expLattice_injective {b : Fin r → ℝ} (hb : LinearIndependent ℤ b) :
    Function.Injective (expLattice b) := by
  intro x y he
  have he' := congrArg (fun u : ℝˣ => u.val) he
  exact congrArg Multiplicative.ofAdd
    (hb.fintypeLinearCombination_injective (Real.exp_injective he'))

theorem expLattice_mem {b : Fin r → ℝ} {x : ℝ} (hx : 0 < x)
    (hu : Real.log x ∈ Submodule.span ℤ (Set.range b)) :
    ∃ u : (expLattice b).range, ((u.val : ℝˣ) : ℝ) = x := by
  rw [← Fintype.range_linearCombination, LinearMap.mem_range] at hu
  obtain ⟨z,hz⟩ := hu
  refine ⟨⟨expLattice b (.ofAdd z), ⟨.ofAdd z,rfl⟩⟩,?_⟩
  change Real.exp (Fintype.linearCombination ℤ b z) = x
  rw [hz,Real.exp_log hx]

/-- Ordered solutions in one positive subgroup, with all nonempty subsums
strictly positive. A solution is an actual function, with no multiplicities
other than its ordered entries. -/
def GroupSolutions (k r : ℕ) (B : ℝ) : Prop :=
  ∃ Γ : Subgroup ℝˣ, (∀ u : Γ, 0 < (u.val : ℝ)) ∧
    Nonempty (Γ ≃* Multiplicative (Fin r → ℤ)) ∧
    ∃ T : Finset (Fin k → Γ), B < T.card ∧
      ∀ x ∈ T, (∑ i, ((x i).val : ℝ)) = 1 ∧
        ∀ s : Finset (Fin k), s.Nonempty → 0 < ∑ i ∈ s, ((x i).val : ℝ)

/-- Every group element belongs to one embedded number field of degree ≤ 2r. -/
def FieldSolutions (k r : ℕ) (B : ℝ) : Prop :=
  ∃ (K : Subfield ℝ) (Γ : Subgroup ℝˣ), SmallField r K ∧
    (∀ u : Γ, (u.val : ℝ) ∈ K) ∧ (∀ u : Γ, 0 < (u.val : ℝ)) ∧
    Nonempty (Γ ≃* Multiplicative (Fin r → ℤ)) ∧
    ∃ T : Finset (Fin k → Γ), B < T.card ∧
      ∀ x ∈ T, (∑ i, ((x i).val : ℝ)) = 1 ∧
        ∀ s : Finset (Fin k), s.Nonempty → 0 < ∑ i ∈ s, ((x i).val : ℝ)

theorem expLattice_field {K : Subfield ℝ} {b : Fin r → ℝ} (hK : ∀ i, b i ∈ fieldLogs K)
    (u : (expLattice b).range) : (u.val : ℝ) ∈ K := by
  obtain ⟨z,hz⟩ := u.property
  rw [← hz]
  change Fintype.linearCombination ℤ b z.toAdd ∈ fieldLogs K
  have hs : Submodule.span ℤ (Set.range b) ≤ fieldLogs K :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hK)
  apply hs
  rw [← Fintype.range_linearCombination]
  exact ⟨_,rfl⟩

theorem Many.field (h : Many k r B) : FieldSolutions k r B := by
  obtain ⟨K,hK,b,hb,hbK,T,hT,ht⟩ := h
  let Γ := (expLattice b).range
  have hΓ (u : Γ) : 0 < (u.val : ℝ) := by
    obtain ⟨z,hz⟩ := u.property
    rw [← hz]
    exact Real.exp_pos _
  have ha (x : T) (i : Fin k) : ∃ u : Γ, (u.val : ℝ) = x.val i := by
    obtain ⟨hp,hu⟩ := (ht x.val x.property).2.1 i
    exact expLattice_mem hp hu
  choose f hf using ha
  have hi : Function.Injective f := by
    intro x y he
    refine Subtype.ext (funext fun i => ?_)
    rw [← hf x i, ← hf y i, he]
  refine ⟨K, Γ, hK, expLattice_field hbK, hΓ, ⟨(MonoidHom.ofInjective (expLattice_injective hb)).symm⟩,
    T.attach.image f, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ hi, Finset.card_attach]
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, fun s hs => Finset.sum_pos (fun _ _ => hΓ _) hs⟩
    simp only [hf]
    exact (ht y.val y.property).1

theorem FieldSolutions.group (h : FieldSolutions k r B) : GroupSolutions k r B := by
  obtain ⟨_,Γ,_,_,hΓ,he,hu⟩ := h
  exact ⟨Γ,hΓ,he,hu⟩

theorem Many.group (h : Many k r B) : GroupSolutions k r B := h.field.group

theorem GroupSolutions.mono {A : ℝ} (h : GroupSolutions k r B) (hAB : A ≤ B) :
    GroupSolutions k r A := by
  obtain ⟨Γ,hΓ,he,T,hT,hx⟩ := h
  exact ⟨Γ,hΓ,he,T,hAB.trans_lt hT,hx⟩

end PositiveUnits
