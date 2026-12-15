module

public import PositiveUnits.GoodBound
public import PositiveUnits.Screen
public import PositiveUnits.Scale

/-!
# The theta comparison after excluding both kinds of dependence

Clip the input Gaussian at exp(−d) before applying the moment estimate.
The discarded points and the short relations together cost at most a
polynomial term plus three times the discounted first moment.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Real Finset
open scoped Real Classical ENNReal

namespace PositiveUnits.Independent
open Moment

variable {ι α : Type*} [Fintype ι]
    {L : Submodule ℤ (Vec ι)} [DiscreteTopology L] [IsZLattice ℝ L]
    {r d : ℕ} {x : α → L} {c c' : ι → ℝ} {i : ι} {t : ℝ}

def Truncated (x : α → L) (c : ι → ℝ) (i : ι) (d : ℕ) (t : ℝ) : Prop :=
  ∀ p : Fin 8 → α, (∀ j, exp (-(d:ℝ)) ≤ gauss (fun k => c k / 2) (x (p j)).val) →
    Both (fun j => (x (p j)).val i) (cutoff d t)

private theorem clip {s : Finset α} {w z : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a, w a * w a = z a) (d : ℕ) :
    ∑ a ∈ s, z a ≤ ∑ a ∈ s.filter (fun a => exp (-(d:ℝ)) ≤ w a), z a +
      discount d * ∑ a ∈ s, w a := by
  have he : exp (-(d:ℝ)) ≤ discount d := by
    apply Real.exp_le_exp.mpr
    linarith [Nat.cast_nonneg (α := ℝ) d]
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg (discount_pos _).le (hw _))
  · rename_i h
    rw [zero_add,← hz]
    exact mul_le_mul_of_nonneg_right ((lt_of_not_ge h).le.trans he) (hw _)

private theorem clipped_bound (hc : ∀ j, 0 < c j) (hc' : ∀ j, 128*c j = c' j)
    (hx : Eligible (fun a => (x a).val i) r)
    (hd : 10000000 ≤ (d:ℝ)) (ht : 0 < t) (hlt : t ≤ 1/4)
    (hs : Truncated x c i d t) {R B : ℝ}
    (hB : exp (305/1000 * d) ≤ B) (hn : ¬ManyFull r (R ^ 8))
    (hBR : B = 4*(R*inflation (Fintype.card ι))) (s : Finset α) :
    ∑ a ∈ s, gauss c (x a).val ≤
      low t B + 4*B*t^(7/16:ℝ) * (theta L c' - 1) +
        3 * discount d * ∑ a ∈ s, gauss (fun j => c j/2) (x a).val := by
  let w := fun a => gauss (fun j => c j/2) (x a).val
  let z := fun a => gauss c (x a).val
  let u := s.filter (fun a => exp (-(d:ℝ)) ≤ w a)
  have hw (a) : 0 ≤ w a := (gauss_pos _ _).le
  have hz (a) : w a * w a = z a := by
    simp only [w,z,gauss,← exp_add,energy,div_mul_eq_mul_div,← Finset.sum_div]
    congr 1
    ring
  have hu : ∑ a ∈ u, w a ≤ ∑ a ∈ s, w a :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hw a)
  have he : Eligible (fun a : u => (x a.val).val i) r := hx.comp Subtype.val Subtype.val_injective
  have hb (p : Fin 8 → u) : Both (fun j => (x (p j).val).val i) (cutoff d t) :=
    hs (fun j => (p j).val) (fun j => (mem_filter.mp (p j).property).2)
  have h := alternative (x := fun a : u => x a.val) hc he
    (cutoff_pos hd ht hlt) hb hn (discount_pos d)
  change ((∑ a ∈ u.attach, z a.val) ≤
      2*(discount d * (∑ a ∈ u.attach, w a.val) + loss (cutoff d t) / discount d ^ 7)) ∨
    (∑ a ∈ u.attach, z a.val)^8 ≤
      (4*(R*inflation (Fintype.card ι)))^8 * theta L (fun j => 128*c j) at h
  rw [sum_attach, sum_attach,← hBR,show (fun j => 128*c j) = c' from funext hc'] at h
  have ht₁ := sub_nonneg.mpr (theta_one_le
    (fun j => (mul_pos (by norm_num : (0:ℝ) < 128) (hc j)).trans_eq (hc' j)) L)
  have hB1 : 1 ≤ B := (one_le_exp_iff.mpr (by positivity)).trans hB
  have hB0 := zero_lt_one.trans_le hB1
  have hδ := discount_pos d
  change ∑ a ∈ s, z a ≤ _ + 3*discount d * ∑ a ∈ s, w a
  refine (clip hw hz d).trans ?_
  rcases h with h|h
  · have hlow : 2 * (loss (cutoff d t) / discount d ^ 7) ≤ low t B := by
      rw [low,ite_eq_left hlt]
      refine (loss_cost hd ht hlt hB).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact le_mul_of_one_le_right hB0.le (by linarith [Real.sqrt_nonneg t])
    have hnn : 0 ≤ 4*B*t^(7/16:ℝ) * (theta L c' - 1) := by positivity
    linarith only [h, hlow, hnn, mul_le_mul_of_nonneg_left hu hδ.le]
  · have hh := match_scales_of_large (Z := ∑ a ∈ u, z a) hB1 ht ht₁
      (fun ht' => (not_lt.mpr hlt ht').elim) (by rwa [sub_add_cancel])
    linarith only [hh, mul_nonneg hδ.le (sum_nonneg (s := s) (fun a _ => hw a))]

theorem small_grid (hc : ∀ j, 0 < c j) (hc' : ∀ j, 128*c j = c' j)
    (hx : Eligible (fun a => (x a).val i) r)
    (hd : 10000000 ≤ (d:ℝ)) (ht : 0 < t) (hlt : t ≤ 1/4)
    (hs : Truncated x c i d t) {R B : ℝ}
    (hB : exp (305/1000 * d) ≤ B) (hn : ¬ManyFull r (R ^ 8))
    (hBR : B = 4*(R*inflation (Fintype.card ι))) :
    (∑' a, ENNReal.ofReal (gauss c (x a).val)) ≤
      ENNReal.ofReal (low t B) + ENNReal.ofReal (4*B*t^(7/16:ℝ)) *
        ENNReal.ofReal (theta L c' - 1) +
        ENNReal.ofReal (3 * discount d) *
          ∑' a, ENNReal.ofReal (gauss (fun j => c j/2) (x a).val) := by
  have hp := (exp_pos _).trans_le hB
  have hδ := discount_pos d
  have hθ := sub_nonneg.mpr (theta_one_le
    (fun j => (mul_pos (by norm_num : (0:ℝ) < 128) (hc j)).trans_eq (hc' j)) L)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.sum_le_tsum s)))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (gauss_pos _ _).le),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (gauss_pos _ _).le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (low_nonneg ht hp.le) (by positivity),
    ← ENNReal.ofReal_add (add_nonneg (low_nonneg ht hp.le) (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => (gauss_pos _ _).le)))]
  exact ENNReal.ofReal_le_ofReal (clipped_bound hc hc' hx hd ht hlt hs hB hn hBR s)

end PositiveUnits.Independent
