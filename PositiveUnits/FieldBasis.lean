module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Exact rank without leaving the field of the input points

Restrict the logarithmic span to logarithms of positive field elements.
The smaller lattice is free of no greater rank. To enlarge it to the
specified rank we can always use rational primes.
-/
@[expose] public section
noncomputable section
open Submodule Finset Real
open scoped Classical
namespace PositiveUnits
set_option autoImplicit false
set_option maxHeartbeats 600000

private def lp (p : Nat.Primes) := log (p.val : ℝ)

private theorem unique_exp (T : Finset Nat.Primes) (n : Nat.Primes → ℕ)
    {p : Nat.Primes} (hp : p ∈ T) :
    (∏ q ∈ T, q.val ^ n q).factorization p.val = n p := by
  rw [Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ q.property.ne_zero)]
  rw [sum_eq_single_of_mem p hp]
  · rw [p.property.factorization_pow, Finsupp.single_eq_same]
  · intro q _ hq
    rw [q.property.factorization_pow, Finsupp.single_eq_of_ne]
    exact fun h => hq (Subtype.ext h.symm)

/-- Logarithms of different rational primes have no integral relation. -/
private theorem primes_independent : LinearIndependent ℤ lp := by
  refine linearIndependent_iff'.mpr ?_
  intro T a ha p hp
  let f := fun q => (a q).toNat
  let g := fun q => (-a q).toNat
  have h (q) : ((f q : ℝ) - (g q : ℝ)) = (a q : ℝ) := by
    exact_mod_cast (show (f q : ℤ) - (g q : ℤ) = a q by unfold f g; omega)
  have he : ∑ q ∈ T, (f q : ℝ) * lp q = ∑ q ∈ T, (g q : ℝ) * lp q := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp only [← sub_mul, h, ← zsmul_eq_mul]
    exact ha
  have e (b : Nat.Primes → ℕ) :
      exp (∑ q ∈ T, (b q : ℝ) * lp q) = ((∏ q ∈ T, q.val ^ b q : ℕ) : ℝ) := by
    rw [exp_sum, Nat.cast_prod]
    refine prod_congr rfl fun q _ => ?_
    rw [exp_nat_mul, lp, exp_log (Nat.cast_pos.mpr q.property.pos), Nat.cast_pow]
  have hh : (∏ q ∈ T, q.val ^ f q) = (∏ q ∈ T, q.val ^ g q) := by
    apply Nat.cast_injective (R := ℝ)
    rw [← e, ← e, he]
  have hx := congrArg (fun n : ℕ => n.factorization p.val) hh
  change (∏ q ∈ T, q.val ^ f q).factorization p.val =
    (∏ q ∈ T, q.val ^ g q).factorization p.val at hx
  rw [unique_exp T f hp, unique_exp T g hp] at hx
  unfold f g at hx
  omega

theorem exp_int_mul (x : ℝ) (n : ℤ) : exp ((n:ℝ)*x) = exp x ^ n := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.exp_int_mul,
    Complex.ofReal_zpow,Complex.ofReal_exp]

def fieldLogs (K : Subfield ℝ) : Submodule ℤ ℝ where
  carrier := {x | exp x ∈ K}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change exp (x+y) ∈ K
    rw [exp_add]
    exact K.mul_mem hx hy
  smul_mem' := by
    intro n x hx
    change exp (n • x) ∈ K
    rw [zsmul_eq_mul, exp_int_mul]
    exact K.zpow_mem hx n

private theorem unused_prime (V : Submodule ℤ ℝ) [Module.Finite ℤ V] :
    ∃ p : Nat.Primes, ∀ z : ℤ, z • lp p ∈ V → z = 0 := by
  by_contra! h
  choose n hn hn' using h
  let v : Nat.Primes → V := fun p => ⟨n p • lp p, hn p⟩
  have hv : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp V.subtype
    refine linearIndependent_iff'.mpr ?_
    intro T a ha p hp
    have he : ∑ q ∈ T, (a q * n q) • lp q = 0 := by
      simp only [mul_smul]
      exact ha
    exact (mul_eq_zero.mp
      (linearIndependent_iff'.mp primes_independent T (fun q => a q * n q) he p hp)).resolve_right
        (hn' p)
  exact (Infinite.not_finite (α := Nat.Primes)) hv.finite

private theorem extend_field (K : Subfield ℝ) {n r : ℕ} {b : Fin n → ℝ}
    (hb : LinearIndependent ℤ b) (hK : ∀ i, b i ∈ fieldLogs K) (h : n ≤ r) :
    ∃ b' : Fin r → ℝ, LinearIndependent ℤ b' ∧ (∀ i, b' i ∈ fieldLogs K) ∧
      span ℤ (Set.range b) ≤ span ℤ (Set.range b') := by
  induction r, h using Nat.le_induction with
  | base => exact ⟨b, hb, hK, le_rfl⟩
  | succ m _ ih =>
    obtain ⟨v,hv,hvK,hsub⟩ := ih
    let W := span ℤ (Set.range v)
    let _ : Module.Finite ℤ W := Module.Finite.span_of_finite _ (Set.finite_range v)
    obtain ⟨p,hp⟩ := unused_prime W
    refine ⟨Fin.cons (lp p) v, hv.finCons' (lp p) v ?_, ?_, hsub.trans (span_mono ?_)⟩
    · intro z y hy he
      exact hp z (by rw [eq_neg_of_add_eq_zero_left he]; exact W.neg_mem hy)
    · refine Fin.cases ?_ (fun i => ?_)
      · change exp (lp p) ∈ K
        rw [lp, exp_log (Nat.cast_pos.mpr p.property.pos)]
        exact natCast_mem K _
      · rw [Fin.cons_succ]
        exact hvK i
    · rintro _ ⟨i,rfl⟩
      exact ⟨i.succ, Fin.cons_succ ..⟩

/-- The given spanning set can itself contain logarithms of numbers
outside K. Only field-valued points in its span have to be covered. -/
theorem field_cover (K : Subfield ℝ) (s : Finset ℝ) {r : ℕ} (h : s.card ≤ r) :
    ∃ b : Fin r → ℝ, LinearIndependent ℤ b ∧ (∀ i, b i ∈ fieldLogs K) ∧
      span ℤ (s : Set ℝ) ⊓ fieldLogs K ≤ span ℤ (Set.range b) := by
  let W := span ℤ (s : Set ℝ)
  let V := W ⊓ fieldLogs K
  let _ : Module.Finite ℤ W := Module.Finite.span_of_finite _ s.finite_toSet
  have hW : V ≤ W := inf_le_left
  let _ : Module.Finite ℤ V := Module.Finite.of_injective
    (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
  let b := Module.finBasis ℤ V
  have hi : LinearIndependent ℤ (V.subtype ∘ b) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hr : Module.finrank ℤ V ≤ r := (Submodule.finrank_mono hW).trans
    ((finrank_span_finset_le_card s).trans h)
  have he : span ℤ (Set.range (V.subtype ∘ b)) = V := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hk (i) : (V.subtype ∘ b) i ∈ fieldLogs K := (b i).property.2
  obtain ⟨c,hc,hcK,hs⟩ := extend_field K hi hk hr
  rw [he] at hs
  exact ⟨c,hc,hcK,hs⟩

end PositiveUnits
