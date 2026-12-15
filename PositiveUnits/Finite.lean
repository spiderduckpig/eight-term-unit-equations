module

public import PositiveUnits.Target
public import PositiveUnits.Theta

/-!
# From a shifted Gaussian sum to a plentiful positive fibre

At any positive scale, failure of the unit equation bound gives two
simultaneous estimates. The eighth moment uses a centered convolution.
The elementary first moment omits the lattice origin.
-/

@[expose] public section
noncomputable section
open scoped Real Classical BigOperators ENNReal
open Finset
namespace PositiveUnits

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {ι α : Type*} [Fintype ι]
variable {L : Submodule ℤ (EuclideanSpace ℝ ι)} [DiscreteTopology L] [IsZLattice ℝ L]

/-- An injective family in the lattice, positive in one coordinate,
with the logarithms of that coordinate in one low-rank coset. -/
structure Admissible (x : α → L) (r : ℕ) : Prop where
  inj : Function.Injective x
  pos : ∃ i : ι, Eligible (fun a => (x a).val i) r

omit [Fintype ι] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem Admissible.comp {x : α → L} {r : ℕ} (hx : Admissible x r)
    {β : Type*} (f : β → α) (hf : Function.Injective f) : Admissible (x ∘ f) r := by
  obtain ⟨i,he⟩ := hx.pos
  exact ⟨hx.inj.comp hf, i, he.comp f hf⟩

def theta (L : Submodule ℤ (EuclideanSpace ℝ ι)) (c : ι → ℝ) := ∑' v : L, gauss c v.val

variable {c : ι → ℝ} (hc : ∀ i, 0 < c i)
include hc

theorem theta_one_le (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L] [IsZLattice ℝ L] :
    1 ≤ theta L c := by
  have hs : Summable (fun v : L => gauss c v.val) := by
    simpa using gauss_summable L hc 0
  have ht := hs.le_tsum (0 : L) (fun _ _ => (gauss_pos _ _).le)
  simpa [theta, gauss, energy] using ht

variable [Fintype α] {r : ℕ} {x : α → L}

/-- The first moment uses injectivity and the fact that all inputs are nonzero. -/
theorem sum_le_tail (hx : Admissible x r) :
    (∑ a, gauss c (x a).val) ≤ theta L c - 1 := by
  obtain ⟨i, _, hi, _⟩ := hx.pos
  have hs : Summable (fun v : L => gauss c v.val) := by
    simpa using gauss_summable L hc 0
  have h0 : (0 : L) ∉ univ.image x := by
    intro h
    obtain ⟨a, _, ha⟩ := mem_image.mp h
    simpa [ha] using hi a
  have ht := hs.sum_le_tsum (insert 0 (univ.image x)) (fun _ _ => (gauss_pos _ _).le)
  rw [sum_insert h0, sum_image hx.inj.injOn,
    show gauss c (0 : L).val = 1 by simp [gauss, energy], add_comm] at ht
  exact le_sub_iff_add_le.mpr ht

theorem sum_pow_le_theta (hx : Admissible x r)
    {R : ℝ} (h : ¬Many 8 r (R ^ 8)) :
    (∑ a, gauss c (x a).val) ^ 8 ≤ R ^ 8 * theta L c := by
  let y : α → ι → ℝ := fun a => (x a).val
  let p : (Fin 8 → α) → L := fun f => ∑ j, x (f j)
  let T := univ.image p
  let shift : (EuclideanSpace ℝ ι) := WithLp.toLp 2 (-(∑ _j : Fin 8, center c y))
  let F : L → ℝ := fun v => gauss c (v.val + shift)
  obtain ⟨i, hinj, hi, hK, s, z, hs, hz⟩ := hx.pos
  have hp (f : Fin 8 → α) : (p f).val i = ∑ j, (x (f j)).val i := by
    simp [p]
  have hcard (v : L) : ((univ.filter fun f => p f = v).card : ℝ) ≤ R ^ 8 := by
    let a : α → ℝ := fun a => (x a).val i
    have ha : Function.Injective a := hinj
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      (fiber_le h (by positivity) (by decide) a ha hi s z hs hz hK (v.val i))
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _, (hp f).symm.trans
      (congrArg (fun v : L => v.val i) (mem_filter.mp hf).2)⟩
  have he (f : Fin 8 → α) : gauss c (∑ j, (y (f j) - center c y)) = F (p f) := by
    apply congrArg (gauss c)
    funext w
    simp [y, p, shift, Finset.sum_apply, sum_add_distrib, sub_eq_add_neg]
  refine (gauss_tuples (fun i => (hc i).le) y 8).trans ?_
  simp only [he]
  calc
    _ = ∑ v ∈ T, ∑ f ∈ univ.filter (fun f => p f = v), F (p f) :=
      (sum_fiberwise_of_maps_to (fun f hf => mem_image_of_mem p hf) _).symm
    _ ≤ ∑ v ∈ T, R ^ 8 * F v := by
      refine sum_le_sum fun v _ => ?_
      rw [sum_congr rfl (g := fun _ => F v)
        (fun f hf => congrArg F (mem_filter.mp hf).2), sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard v) (gauss_pos _ _).le
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (finite_theta_le L hc shift T) (by positivity)

end PositiveUnits
