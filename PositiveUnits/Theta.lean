module

public import PositiveUnits.Center
public import UnitDistance.Upstream.AINTLIB.CompletedZeta.ThetaLattice

/-!
# A Gaussian lattice sum is maximized at zero

Use the lattice Poisson formula and Gaussian Fourier transform from the
bundled AINTLIB code. Translation only changes the phase, and the Fourier
coefficients before translation are nonnegative.
-/
@[expose] public section
noncomputable section
open TopologicalSpace MeasureTheory DedekindResidue
open scoped Real Classical FourierTransform RealInnerProductSpace

namespace PositiveUnits

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]
variable (L : Submodule ℤ (EuclideanSpace ℝ ι))

private theorem norm_translation (g : C((EuclideanSpace ℝ ι), ℂ)) (r w : (EuclideanSpace ℝ ι)) :
    ‖𝓕 (⇑(g.comp (ContinuousMap.addRight r))) w‖ = ‖𝓕 (⇑g) w‖ := by
  change ‖VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (EuclideanSpace ℝ ι))
    (⇑g ∘ fun x => x + r) w‖ = _
  rw [VectorFourier.fourierIntegral_comp_add_right, Circle.norm_smul]
  rfl

private theorem norm_summable_translation (g : C((EuclideanSpace ℝ ι), ℂ))
    (h : ∀ K : Compacts (EuclideanSpace ℝ ι), Summable fun v : L =>
        ‖(g.comp (ContinuousMap.addRight (v : (EuclideanSpace ℝ ι)))).restrict (K : Set (EuclideanSpace ℝ ι))‖)
    (r : (EuclideanSpace ℝ ι)) (K : Compacts (EuclideanSpace ℝ ι)) :
    Summable fun v : L => ‖((g.comp (ContinuousMap.addRight r)).comp
      (ContinuousMap.addRight (v : (EuclideanSpace ℝ ι)))).restrict (K : Set (EuclideanSpace ℝ ι))‖ := by
  let K' := K.map (fun x => x + r) (continuous_id.add continuous_const)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) (h K')
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  have hx : x.val + r ∈ (K' : Set (EuclideanSpace ℝ ι)) := ⟨x, x.property, rfl⟩
  change ‖g (x.val + v.val + r)‖ ≤ _
  rw [add_right_comm]
  exact ContinuousMap.norm_coe_le_norm
    ((g.comp (ContinuousMap.addRight v.val)).restrict (K' : Set (EuclideanSpace ℝ ι))) ⟨_, hx⟩

private theorem summable_at (g : C((EuclideanSpace ℝ ι), ℂ))
    (h : ∀ K : Compacts (EuclideanSpace ℝ ι), Summable fun v : L =>
        ‖(g.comp (ContinuousMap.addRight (v : (EuclideanSpace ℝ ι)))).restrict (K : Set (EuclideanSpace ℝ ι))‖) :
    Summable (fun v : L => g v) := by
  let K : Compacts (EuclideanSpace ℝ ι) := ⟨{0}, isCompact_singleton⟩
  refine Summable.of_norm_bounded (h K) fun v => ?_
  have hv := ContinuousMap.norm_coe_le_norm
    ((g.comp (ContinuousMap.addRight v.val)).restrict (K : Set (EuclideanSpace ℝ ι))) ⟨0, rfl⟩
  change ‖g (0 + v.val)‖ ≤ _ at hv
  simpa only [zero_add] using hv

private theorem gauss_coe (c : ι → ℝ) (y : (EuclideanSpace ℝ ι)) :
    weightedGaussianCM c y = (gauss c y : ℂ) := by
  simp only [weightedGaussianCM, ContinuousMap.coe_mk, gauss, energy,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_pow, neg_mul]

private theorem bounds {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (∀ i, a ≤ c i) ∧ (∀ i, c i ≤ b) := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, 1, one_pos, one_pos, isEmptyElim, isEmptyElim⟩
  | inr h =>
    refine ⟨Finset.univ.inf' Finset.univ_nonempty c,
      Finset.univ.sup' Finset.univ_nonempty c, ?_, ?_,
      fun i => Finset.inf'_le _ (Finset.mem_univ i),
      fun i => Finset.le_sup' _ (Finset.mem_univ i)⟩
    · rw [Finset.lt_inf'_iff]
      exact fun i _ => hc i
    · obtain ⟨i⟩ := h
      exact (hc i).trans_le (Finset.le_sup' _ (Finset.mem_univ i))

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem gauss_summable {c : ι → ℝ} (hc : ∀ i, 0 < c i) (r : (EuclideanSpace ℝ ι)) :
    Summable (fun v : L => gauss c (v.val + r)) := by
  obtain ⟨a, b, ha, _, hca, _⟩ := bounds hc
  have h := summable_at L _ (norm_summable_translation L _
    (summable_norm_restrict_weightedGaussianCM L ha hca) r)
  have hr : Summable (fun v : L => (weightedGaussianCM c (v.val + r)).re) :=
    (Complex.hasSum_re h.hasSum).summable
  simpa only [gauss_coe, Complex.ofReal_re, WithLp.ofLp_add] using hr

/-- Exact domination, including for a translate outside the lattice. -/
theorem theta_translate_le {c : ι → ℝ} (hc : ∀ i, 0 < c i) (r : (EuclideanSpace ℝ ι)) :
    (∑' v : L, gauss c (v.val + r)) ≤ ∑' v : L, gauss c v.val := by
  obtain ⟨a, b, ha, hb, hca, hcb⟩ := bounds hc
  let g := weightedGaussianCM c
  have hl := summable_norm_restrict_weightedGaussianCM L ha hca
  have hf := summable_fourier_weightedGaussianCM L hc hb hcb
  have hf' : Summable fun v : dualZLattice L =>
      𝓕 (⇑(g.comp (ContinuousMap.addRight r))) (v : (EuclideanSpace ℝ ι)) := by
    exact Summable.of_norm_bounded hf.norm fun v => (norm_translation g r v).le
  have hp := tsum_eq_tsum_fourier_zlattice L (g := g.comp (ContinuousMap.addRight r))
    (norm_summable_translation L g hl r) hf'
  have h0 := tsum_eq_tsum_fourier_zlattice L (g := g) hl hf
  have hp' : ((∑' v : L, gauss c (v.val + r) : ℝ) : ℂ) =
      (ZLattice.covolume L volume)⁻¹ • ∑' w : dualZLattice L,
        𝓕 (⇑(g.comp (ContinuousMap.addRight r))) (w : (EuclideanSpace ℝ ι)) := by
    rw [Complex.ofReal_tsum]
    exact (tsum_congr fun v : L => (gauss_coe c (v.val + r)).symm).trans hp
  have h0' : ((∑' v : L, gauss c v.val : ℝ) : ℂ) =
      (ZLattice.covolume L volume)⁻¹ • ∑' w : dualZLattice L, 𝓕 (⇑g) (w : (EuclideanSpace ℝ ι)) := by
    rw [Complex.ofReal_tsum]
    exact (tsum_congr fun v : L => (gauss_coe c v.val).symm).trans h0
  have hd : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have eqn (v : dualZLattice L) : ‖𝓕 (⇑g) (v : (EuclideanSpace ℝ ι))‖ = (𝓕 (⇑g) (v : (EuclideanSpace ℝ ι))).re := by
    unfold g
    rw [fourier_weightedGaussianCM hc, gauss_coe, Complex.real_smul,
      ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity) (gauss_pos _ _).le
  have h := norm_tsum_le_tsum_norm hf'.norm
  simp only [norm_translation, eqn] at h
  rw [← Complex.ofReal_re (∑' v : L, gauss c (v.val + r)),
      ← Complex.ofReal_re (∑' v : L, gauss c v.val), hp', h0',
      Complex.real_smul, Complex.real_smul, Complex.mul_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    (h.trans_eq (Complex.re_tsum hf).symm)) (by positivity)

theorem finite_theta_le {c : ι → ℝ} (hc : ∀ i, 0 < c i) (r : (EuclideanSpace ℝ ι)) (T : Finset L) :
    (∑ v ∈ T, gauss c (v.val + r)) ≤ ∑' v : L, gauss c v.val :=
  ((gauss_summable L hc r).sum_le_tsum T fun _ _ => (gauss_pos _ _).le).trans
    (theta_translate_le L hc r)

end PositiveUnits
