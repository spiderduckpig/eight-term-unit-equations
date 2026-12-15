module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import PositiveUnits.UniformMain

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4500000
open scoped Classical

/-!
# Independent positive solutions to the eight-term unit equation

For each rank r under consideration we choose one number field of degree
at most 2r with a real embedding and one group of positive elements of
its image isomorphic to the free abelian group of rank r. The finite set T
consists of ordered solutions. Its image under the map forgetting order
counts distinct eight-element sets. Each tuple has rationally linearly
independent and multiplicatively independent entries.
-/

/-- At every sufficiently large rank the same group supplies both counts. -/
theorem EightTermUnits.all_large_ranks : ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →+* ℝ) (Γ : Subgroup ℝˣ),
      Module.finrank ℚ F ≤ 2*r ∧ (∀ u : Γ, (u.val : ℝ) ∈ φ.fieldRange) ∧
      (∀ u : Γ, 0 < (u.val : ℝ)) ∧ Nonempty (Γ ≃* Multiplicative (Fin r → ℤ)) ∧
      ∃ T : Finset (Fin 8 → ℝ), ((131001:ℝ)/100000)^r < T.card ∧
        ((131:ℝ)/100)^r < (T.image (fun x => Finset.univ.image x)).card ∧
        ∀ x ∈ T, (∑ i, x i) = 1 ∧ (∀ i, ∃ u : Γ, (u.val : ℝ) = x i) ∧
          (Finset.univ.image x).card = 8 ∧ LinearIndependent ℚ x ∧
          ∀ c : Fin 8 → ℤ, (∏ i, (x i) ^ (c i)) = 1 → c = 0 :=
  Filter.eventually_atTop.1 PositiveUnits.Uniform.eight

/-- The larger bases hold at arbitrarily large ranks. -/
theorem EightTermUnits.arbitrarily_large_ranks (N : ℕ) : ∃ r : ℕ, N ≤ r ∧
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →+* ℝ) (Γ : Subgroup ℝˣ),
      Module.finrank ℚ F ≤ 2*r ∧ (∀ u : Γ, (u.val : ℝ) ∈ φ.fieldRange) ∧
      (∀ u : Γ, 0 < (u.val : ℝ)) ∧ Nonempty (Γ ≃* Multiplicative (Fin r → ℤ)) ∧
      ∃ T : Finset (Fin 8 → ℝ), ((16553:ℝ)/10000)^r < T.card ∧
        ((1655:ℝ)/1000)^r < (T.image (fun x => Finset.univ.image x)).card ∧
        ∀ x ∈ T, (∑ i, x i) = 1 ∧ (∀ i, ∃ u : Γ, (u.val : ℝ) = x i) ∧
          (Finset.univ.image x).card = 8 ∧ LinearIndependent ℚ x ∧
          ∀ c : Fin 8 → ℤ, (∏ i, (x i) ^ (c i)) = 1 → c = 0 :=
  PositiveUnits.Uniform.sequence_eight N
