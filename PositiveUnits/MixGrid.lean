module

public import PositiveUnits.MixBound
public import PositiveUnits.GoodGrid

/-!
# Apply the mixed moment on a countable set

All clipped sets are finite at the moment step. Monotonicity of
nonnegative sums passes the comparison to the full grid.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open NumberField NumberField.InfinitePlace DedekindResidue
open NumberField.mixedEmbedding NumberField.Units NumberField.Units.dirichletUnitTheorem
open MeasureTheory Real Filter Topology Finset
open scoped Classical nonZeroDivisors ENNReal Real

namespace PositiveUnits.Mix

open Moment Independent

variable {F : Type} [Field F] [NumberField F] {α : Type*}
    {L : Submodule ℤ (Vec (index F))} [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} {x : α → L} {c c' : index F → ℝ} {i : index F} {t : ℝ}

omit [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem clip {s : Finset α} (hc : ∀ j, 0 < c j) (d : ℕ) :
    ∑ a ∈ s, cross c (x a).val ≤
      ∑ a ∈ s.filter (fun a => exp (-(d:ℝ)) ≤ halfWeight c (x a).val), cross c (x a).val +
        discount d * ∑ a ∈ s, halfWeight c (x a).val := by
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg (discount_pos _).le (gauss_pos _ _).le)
  · rename_i h
    rw [zero_add]
    exact clipped_point hc (x a).val _ (lt_of_not_ge h)

private theorem clipped_bound (p : Profile F)
    (hc : ∀ j, 0 < c j) (hc' : ∀ j, 128*c j = c' j)
    (hx : Eligible (fun a => (x a).val i) r)
    (hd : 10000000 ≤ deg F) (ht : 0 < t) (hlt : t ≤ 1/4)
    (hs : Truncated x c i (Module.finrank ℚ F) t) {R B : ℝ}
    (hB : exp (305/1000 * deg F) ≤ B) (hn : ¬ManyFull r (R^8))
    (hBR : B = R*boost (Module.finrank ℚ F)) (s : Finset α) :
    ∑ a ∈ s, cross c (x a).val ≤
      PositiveUnits.low t (2*B) + 4*(2*B)*t^(7/16:ℝ) * (theta L c' - 1) +
        3 * discount (Module.finrank ℚ F) * ∑ a ∈ s, halfWeight c (x a).val +
        1/4 * ∑ a ∈ s, gauss c (x a).val := by
  let d := Module.finrank ℚ F
  let w := fun a => halfWeight c (x a).val
  let z := fun a => cross c (x a).val
  let W := fun a => gauss c (x a).val
  let u := s.filter (fun a => exp (-(d:ℝ)) ≤ w a)
  have hw (a) : 0 ≤ w a := (gauss_pos _ _).le
  have hW (a) : 0 ≤ W a := (gauss_pos _ _).le
  have hu : ∑ a ∈ u, w a ≤ ∑ a ∈ s, w a :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hw a)
  have hu' : ∑ a ∈ u, W a ≤ ∑ a ∈ s, W a :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hW a)
  have he : Eligible (fun a : u => (x a.val).val i) r := hx.comp Subtype.val Subtype.val_injective
  have hb (p : Fin 8 → u) : Both (fun j => (x (p j).val).val i) (cutoff d t) :=
    hs (fun j => (p j).val) (fun j => (mem_filter.mp (p j).property).2)
  have h := comparison (x := fun a : u => x a.val) p hc he
    (cutoff_pos hd ht hlt) hb hn (discount_pos d)
  change (max ((∑ a ∈ u.attach, z a.val) -
      (discount d * (∑ a ∈ u.attach, w a.val) + loss (cutoff d t) / discount d ^ 7) -
      (∑ a ∈ u.attach, W a.val)/4) 0)^8 ≤
      (R*boost (Module.finrank ℚ F))^8 * theta L (fun j => 128*c j) at h
  rw [sum_attach,sum_attach,sum_attach,← hBR,show (fun j => 128*c j) = c' from funext hc'] at h
  have ht₁ := sub_nonneg.mpr (theta_one_le
    (fun j => (mul_pos (by norm_num : (0:ℝ) < 128) (hc j)).trans_eq (hc' j)) L)
  have hB1 : 1 ≤ B := (one_le_exp_iff.mpr (mul_nonneg (by norm_num) (deg_pos F).le)).trans hB
  have hB0 := zero_lt_one.trans_le hB1
  have hδ := discount_pos d
  have hlow : 2*(loss (cutoff d t) / discount d ^ 7) ≤ PositiveUnits.low t B := by
    rw [PositiveUnits.low,ite_eq_left hlt]
    refine (loss_cost hd ht hlt hB).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_right hB0.le (by linarith [Real.sqrt_nonneg t])
  rw [← sub_add_cancel (theta L c') 1] at h
  have hh := (le_max_left _ _).trans
    (match_scales_of_large hB1 ht ht₁ (fun ht' => (not_lt.mpr hlt ht').elim) h)
  have hnn : 0 ≤ 4*B*t^(7/16:ℝ) * (theta L c' - 1) := by positivity
  rw [show PositiveUnits.low t (2*B) = 2 * PositiveUnits.low t B by
    rw [PositiveUnits.low,PositiveUnits.low,ite_eq_left hlt,ite_eq_left hlt]; ring]
  refine (clip (x := x) (s := s) hc d).trans ?_
  change ∑ a ∈ u, z a + discount d * ∑ a ∈ s, w a ≤
    _ + 3 * discount d * ∑ a ∈ s, w a + 1/4 * ∑ a ∈ s, W a
  linarith only [hh,hlow,hnn,hu',mul_le_mul_of_nonneg_left hu hδ.le,
    mul_nonneg hδ.le (sum_nonneg (s := s) (fun a _ => hw a)),low_nonneg ht hB0.le]

theorem small_grid (p : Profile F) (hc : ∀ j, 0 < c j) (hc' : ∀ j, 128*c j = c' j)
    (hx : Eligible (fun a => (x a).val i) r)
    (hd : 10000000 ≤ deg F) (ht : 0 < t) (hlt : t ≤ 1/4)
    (hs : Truncated x c i (Module.finrank ℚ F) t) {R B : ℝ}
    (hB : exp (305/1000 * deg F) ≤ B) (hn : ¬ManyFull r (R^8))
    (hBR : B = R*boost (Module.finrank ℚ F)) :
    (∑' a, ENNReal.ofReal (cross c (x a).val)) ≤
      ENNReal.ofReal (PositiveUnits.low t (2*B)) + ENNReal.ofReal (4*(2*B)*t^(7/16:ℝ)) *
        ENNReal.ofReal (theta L c' - 1) +
        ENNReal.ofReal (3 * discount (Module.finrank ℚ F)) *
          ∑' a, ENNReal.ofReal (halfWeight c (x a).val) +
        ENNReal.ofReal (1/4) * ∑' a, ENNReal.ofReal (gauss c (x a).val) := by
  have hp := (exp_pos _).trans_le hB
  have hδ := discount_pos (Module.finrank ℚ F)
  have hθ := sub_nonneg.mpr (theta_one_le
    (fun j => (mul_pos (by norm_num : (0:ℝ) < 128) (hc j)).trans_eq (hc' j)) L)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans ?_ (add_le_add
    (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.sum_le_tsum s)))
    (mul_le_mul' le_rfl (ENNReal.sum_le_tsum s)))
  have hl := low_nonneg ht (show 0 ≤ 2*B by positivity)
  have h₁ : 0 ≤ 4*(2*B)*t^(7/16:ℝ) * (theta L c' - 1) := by positivity
  have h₂ : 0 ≤ 3*discount (Module.finrank ℚ F) * ∑ a ∈ s, halfWeight c (x a).val :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => (gauss_pos _ _).le)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => cross_nn _ _),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (show 0 ≤ halfWeight c _ from (gauss_pos _ _).le)),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (gauss_pos _ _).le),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hl h₁,
    ← ENNReal.ofReal_add (add_nonneg hl h₁) h₂,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hl h₁) h₂)
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => (gauss_pos _ _).le))]
  exact ENNReal.ofReal_le_ofReal (clipped_bound p hc hc' hx hd ht hlt hs hB hn hBR s)

end PositiveUnits.Mix
