module

public import UnitDistance.Octic.Critical.Budget

/-!
# The critical budget with real as well as complex places

This extends the corresponding argument of UnitDistance.Octic.Critical.
The additional integral at real places is dominated by the sinh integral.
We discard the favorable real-place constant. The extra error vanishes
as the Gaussian damping tends to zero.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open NumberField MeasureTheory Set Filter Topology
open UnitDistance.NumberFieldAnalysis UnitDistance.Octic.Critical

namespace PositiveUnits

private def realArch (e x : ℝ) :=
  1 / (2 * Real.cosh (x/2)) * (1 - Real.exp (-e*x^2))

private theorem kernel_realArch (e : ℝ) :
    (∫ y in Ioi (0:ℝ), ((1/(2*Real.cosh (y/2)) : ℝ) : ℂ)*(1-kernel e y)) =
      (((∫ y in Ioi (0:ℝ), realArch e y) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact .of_forall fun y => by
    simp only [realArch, kernel, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]

private theorem realArch_bound {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    (∫ y in Ioi (0:ℝ), realArch e y) ∈ Icc 0 (∫ y in Ioi (0:ℝ), arch e y) := by
  have hfac (x : ℝ) : 0 ≤ 1 - Real.exp (-e*x^2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (sq_nonneg _)))
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] realArch e :=
    .of_forall fun x => mul_nonneg (by have := Real.cosh_pos (x/2); positivity) (hfac x)
  have hi : Integrable (arch e) (volume.restrict (Ioi 0)) := by
    apply ((integrableOn_tvArchIntegrand (by norm_num : (0:ℝ) ≤ 1)).const_mul 2).mono'
    · unfold arch
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact arch_le he.le he' hx
  refine ⟨integral_nonneg_of_ae hp, integral_mono_of_nonneg hp hi ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hpos : 0 < Real.sinh (x/2) := Real.sinh_pos_iff.mpr (half_pos hx)
  apply mul_le_mul_of_nonneg_right _ (hfac x)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh (x := x/2)).le (by norm_num))

variable (K : Type*) [Field K] [NumberField K]

theorem mixed_prime_bound (hz : OnLine K) {e a : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (ha : 0 < a) (ha' : a ≤ 1/4) :
    2*(DedekindResidue.primeSideH K a (kernel e) 0).re ≤
      Real.log |NumberField.discr K| + (Module.finrank ℚ K : ℝ)*
        (-(Real.eulerMascheroniConstant+Real.log (8*Real.pi)) +
          2 * ∫ y in Ioi (0:ℝ), arch e y) + pole e := by
  have h := rhs_nonneg K hz he ha ha'
  have hdeg : (InfinitePlace.nrRealPlaces K : ℝ) +
      2*(InfinitePlace.nrComplexPlaces K : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.card_add_two_mul_card_eq_rank K
  have hr : (InfinitePlace.nrRealPlaces K : ℝ) ≤ Module.finrank ℚ K := by
    linarith [Nat.cast_nonneg (α := ℝ) (InfinitePlace.nrComplexPlaces K)]
  have hh := realArch_bound he he'
  have hb := mul_le_mul hr hh.2 hh.1 (Nat.cast_nonneg (Module.finrank ℚ K))
  have hn : 0 ≤ (InfinitePlace.nrRealPlaces K : ℝ) * (Real.pi/2) := by positivity
  rw [rhs, kernel_arch_integral, kernel_realArch] at h
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_im, mul_zero,
    sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  norm_num at h
  rw [hdeg] at h
  unfold pole
  rw [Real.log_abs]
  linarith only [h, hb, hn]

theorem mixed_field_bound (hz : OnLine K) {e : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (J : Finset ℕ) :
    2*(∑ q ∈ J, (primeNormCount K (q+2) : ℝ)*weight e (q+2)) ≤
      Real.log (absoluteDiscriminant K) + (Module.finrank ℚ K : ℝ)*
        (-(Real.eulerMascheroniConstant+Real.log (8*Real.pi)) +
          2 * ∫ y in Ioi (0:ℝ), arch e y) + pole e := by
  have h := mixed_prime_bound K hz he he' (by norm_num : (0:ℝ)<1/4) le_rfl
  have hs := hasSum_prime K e (1/4) he (by norm_num)
  rw [← hs.tsum_eq] at h
  simp only [absoluteDiscriminant_eq_abs] at h ⊢
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ)≤2)) h
  apply Summable.sum_le_tsum J _ hs.summable
  exact fun q _ => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg e
    (by linarith [Nat.cast_nonneg (α := ℝ) q]))

theorem mixed_budget (Ks : ℕ → Type*) [∀ j, Field (Ks j)] [∀ j, NumberField (Ks j)]
    (beta : ℕ → ℝ)
    (hcounts : ∀ q, Tendsto (fun j => normalizedPrimeNormCount (Ks j) (q+2))
      atTop (𝓝 (beta q)))
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    {ell : ℝ} (hdisc : ∀ᶠ j in atTop, Real.log (rootDiscriminant (Ks j)) ≤ ell)
    (hz : ∀ᶠ j in atTop, OnLine (Ks j)) :
    Summable (fun q : ℕ => beta q*cost (q+2)) ∧
      (∑' q : ℕ, beta q*cost (q+2)) ≤ cap ell := by
  have hq (q : ℕ) : 1 < (q:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hn (q : ℕ) : 0 ≤ beta q*cost (q+2) :=
    mul_nonneg (primeNormCount_limit_nonneg Ks beta hcounts q) (cost_pos (hq q)).le
  have hs (J : Finset ℕ) : ∑ q ∈ J, beta q*cost (q+2) ≤ cap ell := by
    have hl : Tendsto (fun e => ∑ q ∈ J, beta q*weight e (q+2)) (𝓝[>] 0)
        (𝓝 (∑ q ∈ J, beta q*cost (q+2))) :=
      tendsto_finsetSum J fun q _ => (weight_limit (hq q)).const_mul _
    have hr : Tendsto (fun e => (ell + (-(Real.eulerMascheroniConstant+Real.log (8*Real.pi)) +
        2 * ∫ x in Ioi (0:ℝ), arch e x))/2) (𝓝[>] 0) (𝓝 (cap ell)) := by
      have hm := (((arch_limit.const_mul 2).const_add
        (-(Real.eulerMascheroniConstant+Real.log (8*Real.pi)))) |>.const_add ell).div_const 2
      convert hm using 2
      unfold cap
      ring
    apply le_of_tendsto_of_tendsto hl hr
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with e he he'
    apply finite_weight_limit_le Ks beta hcounts hdegree (pole := pole e) hdisc
    filter_upwards [hz] with j hj
    exact mixed_field_bound (Ks j) hj he (le_of_lt he') J
  exact ⟨summable_of_sum_le hn hs, Real.tsum_le_of_sum_le hn hs⟩

end PositiveUnits
