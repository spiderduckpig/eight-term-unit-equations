module

public import PositiveUnits.FourierKernel
public import PositiveUnits.Finite

/-!
# Positive additive fibres control the sixteenth moment

Expand the eighth power before multiplying by its complex conjugate.
Its coefficients still count sums of eight positive inputs. In particular
the use of differences in the final integral does not require negative
elements of the multiplicative group.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Real MeasureTheory Finset
open scoped Real Classical ComplexConjugate

namespace PositiveUnits.Moment

variable {ι α : Type*} [Fintype ι] [Fintype α]

def total (x : α → Vec ι) (p : Fin 8 → α) := ∑ i, x (p i)
def weight (w : α → ℝ) (p : Fin 8 → α) := ∏ i, w (p i)

theorem wave_pow (x : α → Vec ι) (w : α → ℝ) (ξ : Vec ι) :
    wave x w ξ ^ 8 = wave (total x) (weight w) ξ := by
  let f : Fin 8 → α → ℂ := fun _ a => (w a : ℂ) * phase (x a) ξ
  have he : (∏ i, ∑ a, f i a) = wave x w ξ ^ 8 := by
    simp [f, wave]
  rw [← he, Fintype.prod_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [f, prod_mul_distrib, weight, total, phase_sum, Complex.ofReal_prod]

theorem wave_sq (x : α → Vec ι) (w : α → ℝ) (ξ : Vec ι) :
    ‖wave x w ξ‖^2 =
      (wave (fun p : α × α => x p.1 - x p.2) (fun p => w p.1 * w p.2) ξ).re := by
  have he : wave x w ξ * conj (wave x w ξ) =
      wave (fun p : α × α => x p.1 - x p.2) (fun p => w p.1 * w p.2) ξ := by
    simp only [wave, map_sum, map_mul, Complex.conj_ofReal, Fintype.sum_prod_type,
      phase_sub, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [← he, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem moment_sq (x : α → Vec ι) (w : α → ℝ) (ξ : Vec ι) :
    ‖wave x w ξ‖^16 =
      (wave (fun p : (Fin 8 → α) × (Fin 8 → α) => total x p.1 - total x p.2)
        (fun p => weight w p.1 * weight w p.2) ξ).re := by
  rw [← wave_sq, ← wave_pow, norm_pow, ← pow_mul]

theorem weight_sum_sq (w : α → ℝ) :
    ∑ p, weight w p ^ 2 = (∑ a, w a ^ 2)^8 := by
  let f : Fin 8 → α → ℝ := fun _ a => w a ^ 2
  have he : (∏ i, ∑ a, f i a) = (∑ a, w a ^ 2)^8 := by simp [f]
  rw [← he, Fintype.prod_sum]
  exact sum_congr rfl fun p _ => (prod_pow _ 2 (fun i => w (p i))).symm

/-- The row estimate alone is enough after symmetrizing. -/
theorem row_bound {C : ℝ} (v : α → ℝ) (D : α → α → ℝ)
    (h0 : ∀ i j, 0 ≤ D i j) (hs : ∀ i j, D i j = D j i)
    (h : ∀ i, ∑ j, D i j ≤ C) :
    (∑ p : α × α, v p.1 * v p.2 * D p.1 p.2) ≤ C * ∑ i, v i ^ 2 := by
  have h1 : (∑ i, ∑ j, v i ^ 2 * D i j) ≤ C * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have h2 : (∑ i, ∑ j, v j ^ 2 * D i j) ≤ C * ∑ i, v i ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h1
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
      congrArg (v j ^ 2 * ·) (hs i j)
  rw [Fintype.sum_prod_type]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  refine le_trans ?_ (show (∑ i, ∑ j, v i ^ 2 * D i j) + (∑ i, ∑ j, v j ^ 2 * D i j) ≤
    2*(C * ∑ i, v i ^ 2) by linarith)
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  linarith only [mul_nonneg (sq_nonneg (v i - v j)) (h0 i j)]

variable {L : Submodule ℤ (Vec ι)} [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} {x : α → L} {c : ι → ℝ} {R : ℝ}

/-- The bound on rows works for any finite list of lattice elements. -/
theorem row_mapped {β : Type*} [Fintype β] (hc : ∀ i, 0 < c i)
    (p : β → L) (v : L)
    (hcard : ∀ w, ((univ.filter fun j => v - p j = w).card : ℝ) ≤ R^8) :
    (∑ j, gauss c (v.val - (p j).val)) ≤ R^8 * theta L c := by
  let s : β → L := fun j => v - p j
  let T := univ.image s
  let G : L → ℝ := fun w => gauss c w.val
  have hsum : Summable (fun w : L => gauss c w.val) := by
    simpa using gauss_summable L hc 0
  calc
    _ = ∑ p, G (s p) := by
      exact sum_congr rfl fun p _ => by simp [G,s]
    _ = ∑ w ∈ T, ∑ p ∈ univ.filter (fun p => s p = w), G (s p) :=
      (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem s hp) _).symm
    _ ≤ ∑ w ∈ T, R^8 * G w := by
      refine sum_le_sum fun w _ => ?_
      rw [sum_congr rfl (g := fun _ => G w)
        (fun p hp => congrArg G (mem_filter.mp hp).2), sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard w) (gauss_pos _ _).le
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum T (fun _ _ => (gauss_pos _ _).le)) (by positivity)


omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Integrate the squared modulus of any finite wave with the given row bound. -/
theorem upper_mapped {β : Type*} [Fintype β] (hc : ∀ i, 0 < c i)
    (y : β → Vec ι) (w : β → ℝ)
    (hr : ∀ p, (∑ q, gauss (fun i => 128*c i) (y p - y q)) ≤
      R^8 * theta L (fun i => 128*c i)) :
    Integrable (fun ξ => test c (1/128) ξ * ‖wave y w ξ‖^2) ∧
    (∫ ξ, test c (1/128) ξ * ‖wave y w ξ‖^2) ≤
      mass c (1/128) * (R^8 * theta L (fun i => 128*c i) * ∑ p, w p ^ 2) := by
  let c' := fun i => 128*c i
  let D := fun p q => gauss c' (y p - y q)
  have h0 (p q) : 0 ≤ D p q := (gauss_pos _ _).le
  have hs (p q) : D p q = D q p := by
    simp only [D, gauss, energy, Pi.sub_apply]
    congr 3
    exact sum_congr rfl fun i _ => by rw [sub_sq_comm]
  have ht := test_wave hc (by norm_num : (0:ℝ) < 1/128)
    (fun p : β × β => y p.1 - y p.2) (fun p => w p.1 * w p.2)
  have he : (fun i => c i / (1/128)) = c' := by funext i; unfold c'; ring
  simp_rw [he, ← wave_sq] at ht
  refine ⟨ht.1, ht.2.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (row_bound w D h0 hs hr) (mass_pos hc (by norm_num)).le

/-- Fix one tuple sum v and sum the Gaussian over differences in the lattice. -/
theorem row (hc : ∀ i, 0 < c i) (hx : Admissible x r)
    (hn : ¬Many 8 r (R^8)) (v : L) :
    (∑ p : Fin 8 → α, gauss c (v.val - total (fun i => (x i).val) p)) ≤
      R^8 * theta L c := by
  let s : (Fin 8 → α) → L := fun p => v - ∑ i, x (p i)
  obtain ⟨i,hi,hp,hK,U,z,hU,hz⟩ := hx.pos
  have hcard (w : L) : ((univ.filter fun p => s p = w).card : ℝ) ≤ R^8 := by
    let a : α → ℝ := fun j => (x j).val i
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      (fiber_le hn (by positivity) (by decide) a hi hp U z hU hz hK (v.val i - w.val i))
    intro p h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (mem_filter.mp h).2]
    simp [s,a]
  simpa only [total,Submodule.coe_sum] using
    row_mapped hc (fun p : Fin 8 → α => ∑ i, x (p i)) v hcard

theorem moment_upper (hc : ∀ i, 0 < c i) (hx : Admissible x r)
    (hn : ¬Many 8 r (R^8)) (w : α → ℝ) :
    let f := wave (fun i => (x i).val) w
    Integrable (fun ξ => test c (1/128) ξ * ‖f ξ‖^16) ∧
    (∫ ξ, test c (1/128) ξ * ‖f ξ‖^16) ≤
      mass c (1/128) * (R^8 * theta L (fun i => 128*c i) * (∑ a, w a ^ 2)^8) := by
  let y := fun i => (x i).val
  let c' := fun i => 128*c i
  have hr (p : Fin 8 → α) : ∑ q, gauss c' (total y p - total y q) ≤ R^8 * theta L c' := by
    have hc' (i) : 0 < c' i := mul_pos (by norm_num) (hc i)
    simpa only [total, y, Submodule.coe_sum] using row hc' hx hn (∑ i, x (p i))
  have H := upper_mapped hc (total y) (weight w) hr
  rw [weight_sum_sq] at H
  simp_rw [← wave_pow, norm_pow, ← pow_mul] at H
  exact H

end PositiveUnits.Moment
