module

public import PositiveUnits.UniformBound

/-!
# Paying for clipped points and short relations separately

Discarded points contribute at most the gate times K.
The retained points contribute at most delta times H.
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

namespace PositiveUnits.Uniform

open Moment
open Mix (one whereAt at_place sum_by_place)
open Physical (Blend)

open Independent hiding discount discount_pos

private theorem loss_bound {B : ℝ} {t : ℝ} {d : ℕ} (hd : 10000000 ≤ (d:ℝ))
    (ht : 0 < t) (hlt : t ≤ 1/4) (hB : exp (464/1000 * d) ≤ B) :
    2 * (loss (cutoff d t) / delta d ^ 7) ≤ B / t ^ (1/16 : ℝ) := by
  let a := exp ((226/10000)*(d:ℝ))
  have ha : 0 < a := exp_pos _
  have he : Independent.discount d = a * delta d := by
    unfold a Independent.discount delta
    rw [← exp_add]
    congr 1
    ring
  have h₁ : exp (305/1000 * d) ≤ B / a ^ 7 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hB
    unfold a
    rw [← Real.exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hm := mul_le_mul_of_nonneg_right (loss_cost hd ht hlt h₁) (pow_pos ha 7).le
  rw [he,mul_pow] at hm
  convert hm using 1 <;> field_simp

variable {F : Type} [Field F] [NumberField F] {α : Type*}
    {L : Submodule ℤ (Vec (index F))} [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} {x : α → L} {c c' : index F → ℝ} {i : index F} {t : ℝ}

omit [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem below {s : Finset α} (c : index F → ℝ) (d : ℕ) :
    ∑ a ∈ s, HK.value c (x a).val ≤
      ∑ a ∈ s.filter (fun a => gate d ≤ H.value c (x a).val), HK.value c (x a).val +
        gate d * ∑ a ∈ s, K.value c (x a).val := by
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg (gate_pos _).le (K.value_pos _ _).le)
  · rename_i hlow
    rw [zero_add,HK,Blend.value_times]
    exact mul_le_mul_of_nonneg_right (lt_of_not_ge hlow).le
      (K.value_pos _ _).le

private theorem clipped_bound (p : Profile F)
    (hc : ∀ j, 0 < c j) (hc' : ∀ j, 128*c j = c' j)
    (hx : Eligible (fun a => (x a).val i) r)
    (hd : 10000000 ≤ deg F) (ht : 0 < t) (hlt : t ≤ 1/4)
    (hs : Truncated x (fun j => c j/16) i (Module.finrank ℚ F) t) {R B : ℝ}
    (hB : exp (464/1000 * deg F) ≤ B) (hn : ¬ManyFull r (R^8))
    (hBR : B = R*boost (Module.finrank ℚ F)) (s : Finset α) :
    ∑ a ∈ s, HK.value c (x a).val ≤
      PositiveUnits.low t (2*B) + 4*(2*B)*t^(7/16:ℝ) * (theta L c' - 1) +
        gate (Module.finrank ℚ F) * ∑ a ∈ s, K.value c (x a).val +
        delta (Module.finrank ℚ F) * ∑ a ∈ s, H.value c (x a).val +
        1/4 * ∑ a ∈ s, HH.value c (x a).val := by
  let d := Module.finrank ℚ F
  let w := fun a => H.value c (x a).val
  let z := fun a => HK.value c (x a).val
  let W := fun a => HH.value c (x a).val
  let u := s.filter (fun a => gate d ≤ H.value c (x a).val)
  have hW (a) : 0 ≤ W a := (HH.value_pos _ _).le
  have hu : delta d * (∑ a ∈ u, w a) ≤ delta d * ∑ a ∈ s, H.value c (x a).val := by
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
        (H.value_pos _ _).le) (delta_pos d).le
  have hu' : ∑ a ∈ u, W a ≤ ∑ a ∈ s, W a :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hW a)
  have he : Eligible (fun a : u => (x a.val).val i) r := hx.comp Subtype.val Subtype.val_injective
  have hb (p : Fin 8 → u) : Both (fun j => (x (p j).val).val i) (cutoff d t) :=
    hs (fun j => (p j).val) (fun j => eligible hc _ (mem_filter.mp (p j).property).2)
  have h := comparison (x := fun a : u => x a.val) p hc he
    (cutoff_pos hd ht hlt) hb hn (delta_pos d)
  change (max ((∑ a ∈ u.attach, z a.val) -
      (delta d * (∑ a ∈ u.attach, w a.val) + loss (cutoff d t) / delta d ^ 7) -
      (∑ a ∈ u.attach, W a.val)/4) 0)^8 ≤
      (R*boost (Module.finrank ℚ F))^8 * theta L (fun j => 128*c j) at h
  rw [sum_attach,sum_attach,sum_attach,← hBR,show (fun j => 128*c j) = c' from funext hc'] at h
  have ht₁ := sub_nonneg.mpr (theta_one_le
    (fun j => (mul_pos (by norm_num : (0:ℝ) < 128) (hc j)).trans_eq (hc' j)) L)
  have hB1 : 1 ≤ B := (one_le_exp_iff.mpr (mul_nonneg (by norm_num) (deg_pos F).le)).trans hB
  have hB0 := zero_lt_one.trans_le hB1
  have hlow : 2*(loss (cutoff d t) / delta d ^ 7) ≤ PositiveUnits.low t B := by
    rw [PositiveUnits.low,ite_eq_left hlt]
    refine (loss_bound hd ht hlt hB).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_right hB0.le (by linarith [Real.sqrt_nonneg t])
  rw [← sub_add_cancel (theta L c') 1] at h
  have hh := (le_max_left _ _).trans
    (match_scales_of_large hB1 ht ht₁ (fun ht' => (not_lt.mpr hlt ht').elim) h)
  have hnn : 0 ≤ 4*B*t^(7/16:ℝ) * (theta L c' - 1) := by positivity
  rw [show PositiveUnits.low t (2*B) = 2 * PositiveUnits.low t B by
    rw [PositiveUnits.low,PositiveUnits.low,ite_eq_left hlt,ite_eq_left hlt]; ring]
  refine (below (x := x) (s := s) c d).trans ?_
  change ∑ a ∈ u, z a + gate d * ∑ a ∈ s, K.value c (x a).val ≤
    _ + gate d * ∑ a ∈ s, K.value c (x a).val +
      delta d * ∑ a ∈ s, H.value c (x a).val + 1/4 * ∑ a ∈ s, W a
  linarith only [hh,hlow,hnn,hu',hu,low_nonneg ht hB0.le]

theorem small_grid (p : Profile F) (hc : ∀ j, 0 < c j) (hc' : ∀ j, 128*c j = c' j)
    (hx : Eligible (fun a => (x a).val i) r)
    (hd : 10000000 ≤ deg F) (ht : 0 < t) (hlt : t ≤ 1/4)
    (hs : Truncated x (fun j => c j/16) i (Module.finrank ℚ F) t) {R B : ℝ}
    (hB : exp (464/1000 * deg F) ≤ B) (hn : ¬ManyFull r (R^8))
    (hBR : B = R*boost (Module.finrank ℚ F)) :
    (∑' a, ENNReal.ofReal (HK.value c (x a).val)) ≤
      ENNReal.ofReal (PositiveUnits.low t (2*B)) + ENNReal.ofReal (4*(2*B)*t^(7/16:ℝ)) *
        ENNReal.ofReal (theta L c' - 1) +
        ENNReal.ofReal (gate (Module.finrank ℚ F)) *
          ∑' a, ENNReal.ofReal (K.value c (x a).val) +
        ENNReal.ofReal (delta (Module.finrank ℚ F)) *
          ∑' a, ENNReal.ofReal (H.value c (x a).val) +
        ENNReal.ofReal (1/4) * ∑' a, ENNReal.ofReal (HH.value c (x a).val) := by
  have hp := (exp_pos _).trans_le hB
  have hγ := gate_pos (Module.finrank ℚ F)
  have hδ := delta_pos (Module.finrank ℚ F)
  have hθ := sub_nonneg.mpr (theta_one_le
    (fun j => (mul_pos (by norm_num : (0:ℝ) < 128) (hc j)).trans_eq (hc' j)) L)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans ?_ (add_le_add
    (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.sum_le_tsum s)))
      (mul_le_mul' le_rfl (ENNReal.sum_le_tsum s)))
    (mul_le_mul' le_rfl (ENNReal.sum_le_tsum s)))
  have hl := low_nonneg ht (show 0 ≤ 2*B by positivity)
  have h₁ : 0 ≤ 4*(2*B)*t^(7/16:ℝ) * (theta L c' - 1) := by positivity
  have h₂ : 0 ≤ gate (Module.finrank ℚ F) * ∑ a ∈ s, K.value c (x a).val :=
    mul_nonneg hγ.le (sum_nonneg fun _ _ => (K.value_pos _ _).le)
  have h₃ : 0 ≤ delta (Module.finrank ℚ F) * ∑ a ∈ s, H.value c (x a).val :=
    mul_nonneg hδ.le (sum_nonneg fun _ _ => (H.value_pos _ _).le)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (HK.value_pos _ _).le),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (K.value_pos _ _).le),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (H.value_pos _ _).le),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (HH.value_pos _ _).le),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hl h₁,← ENNReal.ofReal_add (add_nonneg hl h₁) h₂,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hl h₁) h₂) h₃,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hl h₁) h₂) h₃)
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => (HH.value_pos _ _).le))]
  exact ENNReal.ofReal_le_ofReal (clipped_bound p hc hc' hx hd ht hlt hs hB hn hBR s)

end PositiveUnits.Uniform
