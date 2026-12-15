module

public import PositiveUnits.MomentGrid

/-!
# Large scales as a shifted Mellin integral of the same positive packet

Use the scaled moment below 1/4. Above 1/4 one can retain the packet
itself with the factor 4 t^(1/256). The second Mellin integral has a
smaller archimedean factor in the fields under consideration.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open NumberField NumberField.Units DedekindResidue MeasureTheory
open scoped Real Classical ENNReal nonZeroDivisors
namespace PositiveUnits.Moment

variable (F : Type) [Field F] [NumberField F]

def scaled (σ : ℝ) := shrink F ^ (-σ) * factor F σ

theorem scaled_pos {σ : ℝ} (hs : 0 < σ) : 0 < scaled F σ :=
  mul_pos (Real.rpow_pos_of_pos (shrink_pos F) _) (factor_pos F hs)

private theorem ray_scaled {b : ℝ} (hb : 0 < b) :
    AntitoneOn (fun t => ray F (b*t)) (Set.Ioi 0) := by
  intro s hs t _ hst
  apply ray_anti F (show 0 < b*s from mul_pos hb hs)
    (show 0 < b*t from mul_pos hb (lt_of_lt_of_le hs hst))
  exact mul_le_mul_of_nonneg_left hst hb.le

theorem mellin_meas (σ : ℝ) :
    AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ (σ - 1)))
      (volume.restrict (Set.Ioi (0:ℝ))) := by
  exact (measurable_id.pow_const _).ennreal_ofReal.aemeasurable

variable {F} {S I : Type} [Fintype S] [Fintype I]
variable (P : S → Place F) (e : I → S → ℕ)

theorem packet_meas {b : ℝ} (hb : 0 < b) :
    AEMeasurable (fun t => packet P e (b*t)) (volume.restrict (Set.Ioi 0)) := by
  apply aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
  intro s hs t ht hst
  refine Finset.sum_le_sum fun i _ => ?_
  have hp : 0 < heckeBeta F * (Ideal.absNorm (marked P (e i)).val : ℝ)^2 :=
    mul_pos (heckeBeta_pos F) (pow_pos (marked_norm_pos P e i) _)
  exact ray_scaled F hp (mul_pos hb hs) (mul_pos hb ht) (mul_le_mul_of_nonneg_left hst hb.le)

def orderSum (σ : ℝ) := ∑ i, (Ideal.absNorm (marked P (e i)).val : ℝ) ^ (-(2*σ))

theorem orderSum_nn (σ : ℝ) : 0 ≤ orderSum P e σ :=
  Finset.sum_nonneg fun i _ => (Real.rpow_pos_of_pos (marked_norm_pos P e i) _).le

theorem orderSum_anti {σ σ' : ℝ} (h : σ ≤ σ') :
    orderSum P e σ' ≤ orderSum P e σ := by
  refine Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
  exact_mod_cast (show 1 ≤ Ideal.absNorm (marked P (e i)).val from
    Ideal.absNorm_pos_of_nonZeroDivisors (marked P (e i)))

theorem packet_integral {σ : ℝ} (hs : 0 < σ) :
    mellin σ (packet P e) = ENNReal.ofReal (factor F σ * orderSum P e σ) := by
  rw [orderSum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    (mul_pos (factor_pos F hs) (Real.rpow_pos_of_pos (marked_norm_pos P e i) _)).le)]
  simp_rw [← ray_mellin F hs (marked_norm_pos P e _)]
  unfold mellin packet
  simp only [Finset.mul_sum]
  rw [lintegral_finsetSum' (f := fun (i : I) (t : ℝ) =>
    ENNReal.ofReal (t ^ (σ-1)) * ray F (heckeBeta F *
      (Ideal.absNorm (marked P (e i)).val : ℝ)^2 * t)) _ (fun i _ => ?_)]
  exact (mellin_meas σ).mul (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
    (ray_scaled F (mul_pos (heckeBeta_pos F) (pow_pos (marked_norm_pos P e i) _))))

theorem packet_scaled_integral {σ : ℝ} (hs : 0 < σ) :
    mellin σ (fun t => packet P e (shrink F*t)) =
      ENNReal.ofReal (scaled F σ * orderSum P e σ) := by
  have h : AEMeasurable (packet P e) (volume.restrict (Set.Ioi 0)) := by
    simpa only [one_mul] using packet_meas P e (by norm_num : (0:ℝ) < 1)
  rw [scaled, mul_assoc, ENNReal.ofReal_mul (Real.rpow_pos_of_pos (shrink_pos F) _).le,
    ← packet_integral P e hs]
  exact lintegral_Ioi_mellin_scale (shrink_pos F) σ _ h

theorem large_rate {t : ℝ} (ht : 1/4 < t) :
    1 ≤ 4 * t ^ (1/256 : ℝ) := by
  rcases le_total t 1 with h | h
  · have hx := Real.self_le_rpow_of_le_one (by linarith : 0 ≤ t) h
      (by norm_num : (1:ℝ)/256 ≤ 1)
    linarith
  · linarith [Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/256)]

theorem scaled_estimate (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : 1 ≤ R) (hn : ¬Many 8 (rank F + Fintype.card S + 1) (R^8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16) :
    scaled F σ * orderSum P e σ ≤
      16 * amplify F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) +
      4 * (scaled F (σ+1/256) * orderSum P e (σ+1/256)) := by
  let η := σ+1/256
  have hy : 0 < η := by unfold η; linarith
  have hr : 0 < amplify F R := zero_lt_one.trans_le (amplify_ge F hR)
  have hz : 0 ≤ (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re := by
    rw [dedekindZeta_real_eq F ht, Complex.ofReal_re]
    exact tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn₁ := mul_nonneg (show 0 ≤ 16*amplify F R by positivity)
    (mul_nonneg (factor_pos F (by linarith : 0 < τ)).le hz)
  have hn₂ := mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (mul_nonneg (scaled_pos F hy).le (orderSum_nn P e η))
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hn₁ hn₂)).mp
  rw [← packet_scaled_integral P e hs, ENNReal.ofReal_add hn₁ hn₂,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 16*amplify F R), ← full_mellin F ht,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ← packet_scaled_integral P e hy]
  unfold mellin
  have hmeas : AEMeasurable (fun t : ℝ => ENNReal.ofReal 4 *
      (ENNReal.ofReal (t ^ (η-1)) * packet P e (shrink F*t)))
      (volume.restrict (Set.Ioi 0)) :=
    aemeasurable_const.mul ((mellin_meas η).mul (packet_meas P e (shrink_pos F)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ hmeas]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have ht0 : 0 < t := ht'
  rcases le_or_gt t (1/4) with hlt|hlt
  · refine le_trans ?_ le_self_add
    have heq : t ^ (σ - 1) * (16 * amplify F R * t ^ (7/16 : ℝ)) =
        16 * amplify F R * t ^ (τ - 1) := by
      rw [mul_left_comm _ (16 * amplify F R), ← Real.rpow_add ht0,
        show σ - 1 + 7/16 = τ - 1 by linarith]
    refine (mul_le_mul' le_rfl (small_packets P e w hp he hR hn ht0 hlt)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * amplify F R * t ^ (7/16 : ℝ)),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), heq,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * amplify F R), mul_assoc]
  · refine le_trans ?_ le_add_self
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [show η - 1 = 1/256 + (σ-1) by unfold η; ring, Real.rpow_add ht0, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (large_rate hlt)

end PositiveUnits.Moment
