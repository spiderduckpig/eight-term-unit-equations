module

public import PositiveUnits.Average

/-!
# Comparing two moments of Hecke's theta function

All classes are summed at the same normalized scale. The Jacobian and the
volumes of the class and unit quotients cancel. This removes the need for
a limiting argument involving the residue at one.
-/
@[expose] public section
noncomputable section
open NumberField NumberField.Units NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open DedekindResidue MeasureTheory
open scoped Classical nonZeroDivisors Real ENNReal
namespace PositiveUnits
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]

def archFactor (σ : ℝ) : ℝ :=
  ∏ w : InfinitePlace F, π ^ (-((mult w : ℝ) * σ)) * Real.Gamma ((mult w : ℝ) * σ)

def factor (σ : ℝ) : ℝ :=
  heckeBeta F ^ (-σ) * ((heckeJacobian F : ℝ) * archFactor F σ)

theorem arch_pos {σ : ℝ} (hσ : 0 < σ) : 0 < archFactor F σ := by
  refine Finset.prod_pos fun w _ => mul_pos (by positivity) (Real.Gamma_pos_of_pos ?_)
  have := mult_pos (w := w)
  positivity

theorem factor_pos {σ : ℝ} (hσ : 0 < σ) : 0 < factor F σ :=
  mul_pos (Real.rpow_pos_of_pos (heckeBeta_pos F) _)
    (mul_pos (by exact_mod_cast heckeJacobian_pos F) (arch_pos F hσ))

def mellin (σ : ℝ) (f : ℝ → ℝ≥0∞) :=
  ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (t ^ (σ - 1)) * f t

theorem ray_anti : AntitoneOn (ray F) (Set.Ioi 0) := by
  intro s hs t _ hst
  refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_
  simp only [gaussTerm, Real.exp_le_exp]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hw (w : InfinitePlace F) : heckeWeights F s u w ≤ heckeWeights F t u w := by
    unfold heckeWeights
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (le_of_lt hs) hst (by positivity)) (Real.exp_pos _).le
  rcases i with w|⟨w,j⟩ <;> exact hw _

private theorem ray_meas : AEMeasurable (ray F) (volume.restrict (Set.Ioi (0:ℝ))) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioi (ray_anti F)

theorem ray_mellin {σ : ℝ} (hσ : 0 < σ) {b : ℝ} (hb : 0 < b) :
    mellin σ (fun t => ray F (heckeBeta F * b^2 * t)) =
      ENNReal.ofReal (factor F σ * b ^ (-(2 * σ))) := by
  have hβ := heckeBeta_pos F
  have hj : 0 < (heckeJacobian F : ℝ) := by exact_mod_cast heckeJacobian_pos F
  unfold mellin
  rw [lintegral_Ioi_mellin_scale (by positivity : 0 < heckeBeta F * b^2) σ _ (ray_meas F)]
  unfold ray
  rw [lintegral_M0_eq F hσ]
  rw [Real.mul_rpow hβ.le (sq_nonneg _), ← Real.rpow_natCast b 2,
    ← Real.rpow_mul hb.le, Nat.cast_ofNat, mul_neg,
    ENNReal.ofReal_mul (factor_pos F hσ).le, factor,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hj.le, ENNReal.ofReal_coe_nnreal]
  unfold archFactor
  ring

theorem full_mellin {τ : ℝ} (hτ : 1 < 2 * τ) :
    mellin τ (fun t => ENNReal.ofReal (heckeF F t - heckeFConst F)) =
      ENNReal.ofReal (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  have ht : 0 < τ := by linarith
  unfold mellin
  rw [lintegral_mellin_heckeF_dev F ht]
  have he (b : NZ F) :
      (((Ideal.absNorm b.val : ℝ)^2) ^ (-τ)) = (Ideal.absNorm b.val : ℝ) ^ (-(2 * τ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_neg]
  simp_rw [he]
  rw [tsum_ideal_ofReal_eq F hτ, dedekindZeta_real_eq F hτ, Complex.ofReal_re,
    ENNReal.ofReal_mul (factor_pos F ht).le, factor,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos (heckeBeta_pos F) _).le,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  rfl

variable {F} {S I : Type} [Fintype S] [Fintype I]
variable (P : S → Place F) (e : I → S → ℕ)

omit [Fintype I] in
theorem marked_norm_pos (i : I) : (0:ℝ) < Ideal.absNorm (marked P (e i)).val :=
  Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors _)

theorem packet_lower {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal (factor F σ *
      ∑ i, (Ideal.absNorm (marked P (e i)).val : ℝ) ^ (-(2 * σ))) ≤
      mellin σ (packet P e) := by
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    (mul_pos (factor_pos F hσ) (Real.rpow_pos_of_pos (marked_norm_pos P e i) _)).le)]
  simp_rw [← ray_mellin F hσ (marked_norm_pos P e _)]
  unfold mellin packet
  simp only [Finset.mul_sum]
  exact lower_sum Finset.univ _

theorem all_packets (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : 1 ≤ R) (hn : ¬Many 8 (rank F + Fintype.card S + 1) (R^8))
    {t : ℝ} (ht : 0 < t) :
    packet P e t ≤ ENNReal.ofReal (16 * R * t ^ (7/16 : ℝ) *
      (heckeF F t - heckeFConst F)) := by
  let g : I → ClassGroup (𝓞 F) := fun i => (ClassGroup.mk0 (marked P (e i)))⁻¹
  have hdev : heckeF F t - heckeFConst F = ∑ C, dev F C t := by
    rw [heckeF, heckeFConst]
    simp only [dev, zeroTerm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
  unfold packet
  rw [← Fintype.sum_fiberwise g, hdev, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (by
    intro C _
    have : 0 ≤ dev F C t := heckeGClass_dev_nonneg F C ht
    have : 0 < R := by linarith
    positivity)]
  refine Finset.sum_le_sum fun C _ => ?_
  let f : {i // g i = C} → S → ℕ := fun i => e i.val
  have hc (i : {i // g i = C}) :
      ClassGroup.mk0 (marked P (f i)) = (ClassGroup.mk0 (rep F C))⁻¹ := by
    rw [rep_class, ← i.property]
    simp [g, f]
  obtain ⟨A⟩ := seeds_of_class hc
  exact packet_le C A w hp (he.comp Subtype.val_injective) ht hR hn

theorem no_many_bound (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : 1 ≤ R) (hn : ¬Many 8 (rank F + Fintype.card S + 1) (R^8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16) :
    factor F σ * (∑ i, (Ideal.absNorm (marked P (e i)).val : ℝ) ^ (-(2 * σ))) ≤
      16 * R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  have hr : 0 < R := by linarith
  have hz : 0 ≤ (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re := by
    rw [dedekindZeta_real_eq F ht, Complex.ofReal_re]
    exact tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (mul_nonneg (factor_pos F (by linarith : 0 < τ)).le hz))).mp
  refine (packet_lower P e hs).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * R), ← full_mellin F ht]
  unfold mellin
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have htp : 0 < t := ht'
  have ht0 : t ^ (σ - 1) * (16 * R * t ^ (7/16 : ℝ)) = 16 * R * t ^ (τ - 1) := by
    rw [mul_left_comm _ (16 * R), ← Real.rpow_add htp,
      show σ - 1 + 7/16 = τ - 1 by linarith]
  refine (mul_le_mul' le_rfl (all_packets P e w hp he hR hn htp)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * R * t ^ (7/16 : ℝ)),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ht0,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * R), mul_assoc]

end PositiveUnits
