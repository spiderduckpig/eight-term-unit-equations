module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A short relation from a lower bound on divisible combinations

If eight real numbers are integrally dependent, reduce their integer
span modulo m in an integral basis of length at most seven. The lower
bound below turns a collision modulo m into an equality. This works
with the additive coordinates or with their logarithms.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset Submodule
open scoped Classical

namespace PositiveUnits.Independent

/-- No nonzero element of the span has a large multiple with small coefficients. -/
def Separated (z : Fin 8 → ℝ) (D : ℕ) : Prop :=
  ∀ (w : ℝ), w ∈ span ℤ (Set.range z) →
    ∀ (m : ℕ) (c : Fin 8 → ℤ), D * (∑ i, (c i).natAbs) < m →
      (m:ℤ) • w = ∑ i, c i • z i → w = 0

def size (D : ℕ) := (16 * D)^7

private theorem more {D : ℕ} (hD : 0 < D) {d : ℕ} (hd : d < 8) :
    (8 * D * size D)^d < size D ^ 8 := by
  have hs : 0 < size D := by unfold size; positivity
  calc
    _ ≤ (8 * D * size D)^7 := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (8 * D)^7 * size D^7 := mul_pow _ _ _
    _ < size D * size D^7 :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by decide)) (by positivity)
    _ = _ := by rw [← pow_succ']

private theorem collide {V : Submodule ℤ ℝ} [Module.Finite ℤ V]
    {B m : ℕ} (hm : 0 < m) (u : (Fin 8 → Fin B) → V)
    (h : m ^ Module.finrank ℤ V < B ^ 8) :
    ∃ (a b : Fin 8 → Fin B) (w : V), a ≠ b ∧ (m:ℤ) • w = u a - u b := by
  let d := Module.finrank ℤ V
  let e : V ≃ₗ[ℤ] (Fin d → ℤ) := (Module.finBasis ℤ V).equivFun
  let _ : NeZero m := ⟨hm.ne'⟩
  let res (a : Fin 8 → Fin B) : Fin d → ZMod m := fun i => (e (u a) i : ZMod m)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt res (by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, ZMod.card]
    exact h)
  have hdiv (i : Fin d) : (m:ℤ) ∣ e (u a - u b) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, map_sub, Pi.sub_apply, Int.cast_sub]
    exact sub_eq_zero.mpr (congrFun he i)
  choose v hv using hdiv
  refine ⟨a,b,e.symm v,hab,e.injective ?_⟩
  rw [map_smul, e.apply_symm_apply]
  exact funext fun i => (hv i).symm

/-- Only a finite list of relations has to be excluded. -/
theorem short_relation {D : ℕ} (hD : 0 < D) {z : Fin 8 → ℝ} (hz : Separated z D)
    (h : ¬LinearIndependent ℤ z) :
    ∃ c : Fin 8 → ℤ, c ≠ 0 ∧ (∀ i, (c i).natAbs < size D) ∧ ∑ i, c i • z i = 0 := by
  let B := size D
  let m := 8 * D * B
  have hm : 0 < m := by unfold m B size; positivity
  let V := span ℤ (Set.range z)
  let _ : Module.Finite ℤ V := Module.Finite.span_of_finite _ (Set.finite_range z)
  have hd : Module.finrank ℤ V < 8 := by
    rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin, not_le] at h
    exact h
  let u : (Fin 8 → Fin B) → V := fun a =>
    ⟨∑ i, (a i).val • z i, V.sum_mem fun i _ =>
      V.toAddSubmonoid.nsmul_mem (subset_span ⟨i,rfl⟩) _⟩
  obtain ⟨a,b,w,hab,he⟩ := collide hm u (more hD hd)
  let c : Fin 8 → ℤ := fun i => ((a i).val:ℤ) - (b i).val
  have hc : c ≠ 0 := by
    intro hh
    apply hab
    funext i
    have hi : ((a i).val:ℤ) - (b i).val = 0 := congrFun hh i
    exact Fin.ext (by omega)
  have hp (i) : (c i).natAbs < B := by
    have := (a i).isLt
    have := (b i).isLt
    unfold c
    omega
  have hl : D * ∑ i, (c i).natAbs < m := by
    have hs : ∑ i, (c i).natAbs < ∑ _ : Fin 8, B :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hp i)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
    exact (Nat.mul_lt_mul_of_pos_left hs hD).trans_eq (by unfold m; ring)
  have he' : (m:ℤ) • w.val = ∑ i, c i • z i := by
    have hh := congrArg (fun p : V => p.val) he
    change (m:ℤ) • w.val = (∑ i, (a i).val • z i) - (∑ i, (b i).val • z i) at hh
    simpa only [c, sub_smul, sum_sub_distrib, natCast_zsmul] using hh
  exact ⟨c,hc,hp,he'.symm.trans (by rw [hz _ w.property m c hl he', smul_zero])⟩

end PositiveUnits.Independent
