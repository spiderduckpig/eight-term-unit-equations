module

public import PositiveUnits.Branches
public import PositiveUnits.Separate
public import Mathlib.RingTheory.Localization.Module

/-!
# Simultaneously linearly and multiplicatively independent solutions

The full property concerns the eight entries after division by their sum.
The number of distinct underlying subsets is measured in the same group.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset Real Filter
open scoped Classical

namespace PositiveUnits.Independent

def Full (x : Inputs) : Prop :=
  LinearIndependent ℚ x ∧ ∀ c : Coeff, ∏ i, (x i) ^ (c i) = 1 → c = 0

theorem full_normed {x : Inputs} (hp : ∀ i, 0 < x i) (h : Good x) : Full (normed x) := by
  have hs : 0 < ∑ i, x i := sum_pos (fun i _ => hp i) univ_nonempty
  constructor
  · apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
    refine linearIndependent_iff'.mpr fun T c hT j hj => ?_
    apply linearIndependent_iff'.mp h.1 T c _ j hj
    simp only [normed,zsmul_eq_mul, ← mul_div_assoc, ← sum_div] at hT
    simp only [zsmul_eq_mul]
    exact (div_eq_zero_iff.mp hT).resolve_right hs.ne'
  · intro c hc
    have hz : ∑ i, c i • log (normed x i) = 0 := by
      apply Real.exp_injective
      rw [exp_sum,exp_zero,← hc]
      refine prod_congr rfl fun i _ => ?_
      rw [zsmul_eq_mul,exp_int_mul,exp_log (show 0 < normed x i from div_pos (hp i) hs)]
    funext i
    exact linearIndependent_iff'.mp h.2 univ c hz i (mem_univ _)

abbrev ManyFull := ManyWith Full

abbrev GoodIndex {α : Type*} (a : α → ℝ) := {p : Fin 8 → α // Good (a ∘ p)}

theorem good_fiber_le {r : ℕ} {B : ℝ} (h : ¬ManyFull r B) (hB : 0 ≤ B)
    {α : Type*} [Fintype α] (a : α → ℝ) (hel : Eligible a r) (y : ℝ) :
    ((univ.filter fun p : GoodIndex a => (∑ i, a (p.val i)) = y).card : ℝ) ≤ B :=
  restricted_fiber_le h hB (by decide) a hel Subtype.val Subtype.val_injective
    (fun p => full_normed (fun _ => hel.2.1 _) p.property) y

def underlying (x : Inputs) := univ.image x

theorem Full.eight_elements {x : Inputs} (h : Full x) : (underlying x).card = 8 := by
  rw [underlying,card_image_of_injective _ h.1.injective,card_univ,Fintype.card_fin]

def Result (r : ℕ) (B C : ℝ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →+* ℝ) (Γ : Subgroup ℝˣ),
    Module.finrank ℚ F ≤ 2*r ∧ (∀ u : Γ, (u.val : ℝ) ∈ φ.fieldRange) ∧
    (∀ u : Γ, 0 < (u.val : ℝ)) ∧ Nonempty (Γ ≃* Multiplicative (Fin r → ℤ)) ∧
    ∃ T : Finset Inputs, B < T.card ∧ C < (T.image underlying).card ∧
      ∀ x ∈ T, (∑ i, x i) = 1 ∧
        (∀ i, ∃ u : Γ, (u.val : ℝ) = x i) ∧ (underlying x).card = 8 ∧ Full x

theorem result {r : ℕ} {B C : ℝ} (h : ManyFull r B) (hcount : C*8^8 ≤ B) :
    Result r B C := by
  obtain ⟨K,⟨F,hF,hN,φ,hd,rfl⟩,b,hb,hbK,T,hT,ht⟩ := h
  let Γ := (expLattice b).range
  have hΓ (u : Γ) : 0 < (u.val : ℝ) := by
    obtain ⟨z,hz⟩ := u.property
    rw [← hz]
    exact exp_pos _
  refine ⟨F,hF,hN,φ,Γ,hd,expLattice_field hbK,hΓ,
    ⟨(MonoidHom.ofInjective (expLattice_injective hb)).symm⟩,T,hT,?_,?_⟩
  · have hr : Separate.Recovers T 0 := by
      intro x y i j
      simp [Separate.split,Separate.multiplier]
    have he : Separate.entries (k := 8) 0 = underlying := by
      funext x
      exact congrArg (fun f : Inputs => univ.image f) (show Separate.split 0 x = x by
        funext i
        simp [Separate.split,Separate.multiplier])
    have hc := Separate.count hr
    rw [he] at hc
    have hl := hcount.trans_lt (hT.trans_le (Nat.cast_le.mpr hc))
    norm_num at hl
    exact hl
  · intro x hx
    obtain ⟨hs,hp,hf⟩ := ht x hx
    exact ⟨hs,fun i => expLattice_mem (hp i).1 (hp i).2,hf.eight_elements,hf⟩

theorem results {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ ManyFull r (b^r)) (N : ℕ) :
    ∃ r : ℕ, N ≤ r ∧ Result r (b^r) (a^r) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha).mpr hab)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (8^8)))
  obtain ⟨r,hr,hw⟩ := h (max N M)
  refine ⟨r,(le_max_left _ _).trans hr,result hw ?_⟩
  have hh := hM r ((le_max_right _ _).trans hr)
  rw [div_pow, le_div_iff₀ (pow_pos ha _)] at hh
  rwa [mul_comm]

end PositiveUnits.Independent
