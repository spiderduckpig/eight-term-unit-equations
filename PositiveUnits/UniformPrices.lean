module

public import PositiveUnits.UniformRoots

/-!
# Five simultaneous Mellin estimates close to one sixteenth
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
open UnitDistance.Sqrt241.Numerics

structure Prices (σ : ℝ) : Prop where
  main : 0.3415444 ≤ log (HK.ratio false σ)
  shifted : log (HK.ratio false (σ+1/256)) ≤ 0.3638
  below : log (K.ratio false σ) ≤ 0.474
  above : log (H.ratio false σ) ≤ 0.4729
  square : log (HH.ratio false σ) ≤ 0.341543

theorem near : ∀ᶠ σ : ℝ in 𝓝[>] (1/16), Prices σ := by
  have hh : Continuous (fun σ : ℝ => HK.ratio false (σ+1/256)) :=
    (HK.continuous_ratio false).comp (continuous_id.add continuous_const)
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [(HK.continuous_ratio false).continuousAt.eventually (lt_mem_nhds mixed_result),
    hh.continuousAt.eventually (gt_mem_nhds shifted_result),
    (K.continuous_ratio false).continuousAt.eventually (gt_mem_nhds dual_result),
    (H.continuous_ratio false).continuousAt.eventually (gt_mem_nhds first_result),
    (HH.continuous_ratio false).continuousAt.eventually (gt_mem_nhds second_result)]
    with σ h₁ h₂ h₃ h₄ h₅
  change 1.4071194 < HK.ratio false σ at h₁
  change HK.ratio false (σ+1/256) < 1.4386 at h₂
  change K.ratio false σ < 1.605 at h₃
  change H.ratio false σ < 1.604 at h₄
  change HH.ratio false σ < 1.407116 at h₅
  constructor
  · have h := log_ge_of_le_logLo (y := 14071194/10000000) (lo := 3415444/10000000)
      (by norm_num) (by decide +kernel)
    push_cast at h
    exact le_trans (by convert h using 1 <;> norm_num)
      (Real.log_le_log (by norm_num) h₁.le)
  · have h := log_le_of_logHi_le (y := 14386/10000) (hi := 3638/10000)
      (by norm_num) (by decide +kernel)
    push_cast at h
    exact (Real.log_le_log (HK.ratio_pos _ _) h₂.le).trans (by convert h using 1 <;> norm_num)
  · have h := log_le_of_logHi_le (y := 1605/1000) (hi := 474/1000)
      (by norm_num) (by decide +kernel)
    push_cast at h
    exact (Real.log_le_log (K.ratio_pos _ _) h₃.le).trans (by convert h using 1 <;> norm_num)
  · have h := log_le_of_logHi_le (y := 1604/1000) (hi := 4729/10000)
      (by norm_num) (by decide +kernel)
    push_cast at h
    exact (Real.log_le_log (H.ratio_pos _ _) h₄.le).trans (by convert h using 1 <;> norm_num)
  · have h := log_le_of_logHi_le (y := 1407116/1000000) (hi := 341543/1000000)
      (by norm_num) (by decide +kernel)
    push_cast at h
    exact (Real.log_le_log (HH.ratio_pos _ _) h₅.le).trans (by convert h using 1 <;> norm_num)

theorem HK_real (σ : ℝ) : HK.ratio true σ = 998768/1000000 := by
  have hb (i : Fin 3 × Digit 15) : HK.base true i = 1 := by
    norm_num [Blend.base,HK,Blend.times,H,K,rate]
  simp only [Blend.ratio,hb,Real.one_rpow,mul_one,Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ j : Digit 15, H.p true i * prob true j) = _
  simp only [← Finset.mul_sum,prob_sum,mul_one,totalH]

theorem HH_real (σ : ℝ) : HH.ratio true σ ≤ 1 := by
  have hb (i : Fin 3 × Fin 3) : HH.base true i = 1 := by
    norm_num [Blend.base,HH,Blend.times,H]
  simp only [Blend.ratio,hb,Real.one_rpow,mul_one,Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ j : Fin 3, H.p true i * H.p true j) ≤ _
  rw [← Finset.sum_mul_sum,totalH]
  norm_num

theorem K_real (σ : ℝ) : K.ratio true σ = (2:ℝ)^σ := by
  have hb (j : Digit 15) : K.base true j = 2 := by
    norm_num [Blend.base,K,rate]
  simp only [Blend.ratio,hb,ite_true,one_mul,← Finset.sum_mul]
  change (∑ j, prob true j) * _ = _
  rw [prob_sum,one_mul]

theorem H_real (σ : ℝ) : H.ratio true σ ≤ (2:ℝ)^σ := by
  have hb (i : Fin 3) : H.base true i = 2 := by
    norm_num [Blend.base,H]
  simp only [Blend.ratio,hb,ite_true,one_mul,← Finset.sum_mul,totalH]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

end PositiveUnits.Uniform
