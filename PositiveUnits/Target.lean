module

public import Mathlib.Algebra.BigOperators.Field
public import PositiveUnits.FieldBasis
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The positive unit equation

A lattice of logarithms with an independent integer basis of length r
parametrizes a free rank-r subgroup of the positive real numbers. A finite
set of ordered tuples records the solutions, so equality of tuples is the
only identification. The basis is chosen inside the field of the points,
including any extra generators used to achieve the exact rank.
-/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Submodule Finset
namespace PositiveUnits

set_option maxHeartbeats 600000

/-- The ambient subfield is the image of a real embedding of a number
field of degree at most twice the rank. -/
def SmallField (r : ℕ) (K : Subfield ℝ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →+* ℝ),
    Module.finrank ℚ F ≤ 2*r ∧ K = φ.fieldRange

theorem SmallField.mono {K : Subfield ℝ} {r n : ℕ} (h : SmallField r K) (hr : r ≤ n) :
    SmallField n K := by
  obtain ⟨F,hF,hN,φ,hd,hK⟩ := h
  exact ⟨F,hF,hN,φ,hd.trans (Nat.mul_le_mul_left _ hr),hK⟩

/-- A logarithmic basis in K and a finite set of strictly positive solutions. -/
def ManyWith {k : ℕ} (P : (Fin k → ℝ) → Prop) (r : ℕ) (bound : ℝ) : Prop :=
  ∃ K : Subfield ℝ, SmallField r K ∧
  ∃ b : Fin r → ℝ, LinearIndependent ℤ b ∧ (∀ i, b i ∈ fieldLogs K) ∧
    ∃ T : Finset (Fin k → ℝ), bound < T.card ∧
      ∀ x ∈ T, (∑ i, x i) = 1 ∧
        (∀ i, 0 < x i ∧ Real.log (x i) ∈ span ℤ (Set.range b)) ∧ P x

def Many (k r : ℕ) (bound : ℝ) : Prop :=
  ManyWith (fun _ : Fin k → ℝ => True) r bound

theorem ManyWith.mono {k r : ℕ} {P : (Fin k → ℝ) → Prop} {A B : ℝ}
    (h : ManyWith P r B) (hab : A ≤ B) : ManyWith P r A := by
  obtain ⟨K,hK,b,hb,hf,T,hT,ht⟩ := h
  exact ⟨K,hK,b,hb,hf,T,hab.trans_lt hT,ht⟩

theorem Many.mono {k r : ℕ} {A B : ℝ} (h : Many k r B) (hab : A ≤ B) : Many k r A :=
  ManyWith.mono h hab

/-- A positive coordinate in a field and in one low-rank coset. -/
def Eligible {α : Type*} (a : α → ℝ) (r : ℕ) : Prop :=
  Function.Injective a ∧ (∀ j, 0 < a j) ∧
    (∃ K : Subfield ℝ, SmallField r K ∧ ∀ j, a j ∈ K) ∧
    ∃ (s : Finset ℝ) (z : ℝ), s.card + 1 ≤ r ∧
      ∀ j, Real.log (a j) - z ∈ span ℤ (s : Set ℝ)

theorem Eligible.comp {α β : Type*} {a : α → ℝ} {r : ℕ} (h : Eligible a r)
    (f : β → α) (hf : Function.Injective f) : Eligible (a ∘ f) r := by
  obtain ⟨hinj,hi,⟨K,hK,hm⟩,s,z,hs,hz⟩ := h
  exact ⟨hinj.comp hf,fun j => hi (f j),⟨K,hK,fun j => hm (f j)⟩,
    s,z,hs,fun j => hz (f j)⟩

/-- All the entries already lie in one multiplicative coset. Normalizing
a fixed sum uses just one further log generator, shared across the fibre. -/
theorem restricted_fiber_le {k r : ℕ} {P : (Fin k → ℝ) → Prop} {B : ℝ}
    (h : ¬ManyWith P r B) (hB : 0 ≤ B) (hk : 0 < k)
    {α β : Type*} [Fintype β] (a : α → ℝ) (hel : Eligible a r)
    (u : β → Fin k → α) (hu : Function.Injective u)
    (hP : ∀ p, P (fun i => a (u p i) / ∑ j, a (u p j))) (y : ℝ) :
    ((univ.filter fun p => (∑ i, a (u p i)) = y).card : ℝ) ≤ B := by
  obtain ⟨ha,hp,hF,s,z,hr,hs⟩ := hel
  let U := univ.filter fun p => (∑ i, a (u p i)) = y
  by_contra! he
  apply h
  obtain ⟨f, hf⟩ := card_pos.mp (Nat.cast_pos.mp (hB.trans_lt he) : 0 < U.card)
  have hy : 0 < y := by
    rw [← (mem_filter.mp hf).2]
    exact sum_pos (fun i _ => hp _) ⟨⟨0, hk⟩, mem_univ _⟩
  let t := insert (z - Real.log y) s
  obtain ⟨K,hK,haK⟩ := hF
  have hyK : y ∈ K := by
    rw [← (mem_filter.mp hf).2]
    exact K.sum_mem fun i _ => haK _
  obtain ⟨b, hb, hbK, hbt⟩ := field_cover K t ((card_insert_le _ _).trans hr)
  let F : β → Fin k → ℝ := fun g i => a (u g i) / y
  have hF : Function.Injective F := by
    intro p v huv
    apply hu
    funext i
    exact ha ((div_left_inj' hy.ne').mp (congrFun huv i))
  refine ⟨K, hK, b, hb, hbK, U.image F, by rw [card_image_of_injective _ hF]; exact he, ?_⟩
  intro x hx
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
  have hgP := hP g
  rw [(mem_filter.mp hg).2] at hgP
  refine ⟨?_, (fun i => ⟨div_pos (hp _) hy, ?_⟩), hgP⟩
  · simp only [F, ← sum_div, (mem_filter.mp hg).2, div_self hy.ne']
  · apply hbt
    refine ⟨?_, show Real.exp (Real.log (a (u g i) / y)) ∈ K from ?_⟩
    · change Real.log (a (u g i) / y) ∈ _
      rw [Real.log_div (hp _).ne' hy.ne',
        show Real.log (a (u g i)) - Real.log y =
          (Real.log (a (u g i)) - z) + (z - Real.log y) by ring]
      exact add_mem (span_mono (show (s : Set ℝ) ⊆ (t : Set ℝ) from
        fun _ hx => mem_insert_of_mem hx) (hs _)) (subset_span (mem_insert_self _ _))
    · rw [Real.exp_log (div_pos (hp _) hy)]
      exact K.div_mem (haK _) hyK

theorem fiber_le {k r : ℕ} {B : ℝ} (h : ¬Many k r B)
    (hB : 0 ≤ B) (hk : 0 < k) {α : Type*} [Fintype α]
    (a : α → ℝ) (ha : Function.Injective a) (hp : ∀ j, 0 < a j)
    (s : Finset ℝ) (z : ℝ) (hr : s.card + 1 ≤ r)
    (hs : ∀ j, Real.log (a j) - z ∈ span ℤ (s : Set ℝ))
    (hF : ∃ K : Subfield ℝ, SmallField r K ∧ ∀ j, a j ∈ K) (y : ℝ) :
    ((univ.filter fun f : Fin k → α => (∑ i, a (f i)) = y).card : ℝ) ≤ B :=
  restricted_fiber_le (P := fun _ : Fin k → ℝ => True) h hB hk a ⟨ha,hp,hF,s,z,hr,hs⟩
    (id : (Fin k → α) → Fin k → α) Function.injective_id (fun _ => trivial) y

end PositiveUnits
