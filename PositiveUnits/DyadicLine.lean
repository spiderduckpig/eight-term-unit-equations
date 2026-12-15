module

public import Mathlib.GroupTheory.Nilpotent

/-!
# A stable central step in a finite 2-group

Given an involution of a finite 2-group preserving a nontrivial normal
subgroup, find an invariant central subgroup of order two inside it.
There is no normality assumption on the subgroup whose cosets we count.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Subgroup
open scoped Classical

namespace PositiveUnits.Dyadic

variable {G : Type} [Group G] [Finite G]

private theorem central_point (h : IsPGroup 2 G) (A : Subgroup G) [A.Normal]
    (ha : A ≠ ⊥) :
    ∃ x : G, x ∈ A ∧ x ∈ center G ∧ x ≠ 1 ∧ x*x = 1 := by
  let _ := h.isNilpotent
  let D := A ⊓ center G
  have ht : D ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal ha
  have hd : Nontrivial D := (Subgroup.nontrivial_iff_ne_bot D).2 ht
  obtain ⟨n,hn,he⟩ := (h.to_subgroup D).nontrivial_iff_card.mp hd
  have hdiv : 2 ∣ Nat.card D := he.symm ▸ dvd_pow_self _ hn.ne'
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=D) 2 hdiv
  have hne : x ≠ 1 := fun he => by rw [he,orderOf_one] at hx; contradiction
  have hsq : x * x = 1 := by rw [← sq,← hx,pow_orderOf_eq_one]
  exact ⟨x.val,x.property.1,x.property.2,fun e => hne (Subtype.ext e),
    congrArg Subtype.val hsq⟩

private theorem fixed_point (h : IsPGroup 2 G) (A : Subgroup G) [A.Normal]
    (ha : A ≠ ⊥) (s : G →* G) (hs : ∀ x, s (s x) = x) (hA : ∀ x ∈ A, s x ∈ A) :
    ∃ x : G, x ∈ A ∧ x ∈ center G ∧ x ≠ 1 ∧ x*x = 1 ∧ s x = x := by
  obtain ⟨x,hx,hc,hne,h2⟩ := central_point h A ha
  by_cases he : s x = x
  · exact ⟨x,hx,hc,hne,h2,he⟩
  have hd : s x ∈ center G := by
    refine mem_center_iff.mpr fun y => ?_
    simpa only [map_mul,hs] using congrArg s (mem_center_iff.mp hc (s y))
  have hm := mem_center_iff.mp hc (s x)
  refine ⟨x*s x,A.mul_mem hx (hA _ hx),(center G).mul_mem hc hd,?_,?_,?_⟩
  · intro h₁
    exact he (mul_left_cancel (h₁.trans h2.symm))
  · have hy : s x*s x = 1 := by rw [← map_mul,h2,map_one]
    rw [mul_assoc,← mul_assoc (s x),hm,mul_assoc x (s x),hy,mul_one,h2]
  · rw [map_mul,hs,hm]

theorem fixed_line (h : IsPGroup 2 G) (A : Subgroup G) [A.Normal]
    (ha : A ≠ ⊥) (s : G →* G) (hs : ∀ x, s (s x) = x) (hA : ∀ x ∈ A, s x ∈ A) :
    ∃ T : Subgroup G, T.Normal ∧ Nat.card T = 2 ∧ T ≤ A ∧ ∀ x ∈ T, s x = x := by
  obtain ⟨x,hx,hc,hne,h2,he⟩ := fixed_point h A ha s hs hA
  have hd : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [sq,h2])
  have ho := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left
    (fun h₀ => hne (orderOf_eq_one_iff.mp h₀))
  refine ⟨zpowers x,normal_of_le_center (zpowers_le.mpr hc),
    (Nat.card_zpowers x).trans ho,zpowers_le.mpr hx,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [map_zpow,he]

/-- Adjoining a normal subgroup of cardinality two identifies at most
two old cosets. K need not be normal. -/
theorem at_most_two (K T : Subgroup G) [T.Normal] (ht : Nat.card T = 2) :
    K.index ≤ 2*(K ⊔ T).index := by
  let f : K × T → (K ⊔ T : Subgroup G) := fun x =>
    ⟨x.1.val * x.2.val, mul_mem_sup x.1.property x.2.property⟩
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a,ha,b,hb,he⟩ := mem_sup_of_normal_right.mp x.property
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext he⟩
  have hh := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod,ht] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=K))
  rw [K.card_mul_index,← mul_assoc,← (K ⊔ T).card_mul_index]
  exact Nat.mul_le_mul_right _ hh

end PositiveUnits.Dyadic
