module

public import PositiveUnits.UniformNet
public import PositiveUnits.UniformPayment
public import PositiveUnits.UniformCosts
public import PositiveUnits.DyadicRate
public import PositiveUnits.MixPrime

/-!
# Choose the same parameter for both rank estimates
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Real Topology Finset
open UnitDistance.NumberFieldAnalysis UnitDistance.Octic.Critical
open UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics
open scoped Classical

namespace PositiveUnits.Uniform

theorem affordable {σ : ℝ} (hs : 0 < σ) (hσ : σ < 6251/100000) :
    Affordable basicCut 0.1 σ := by
  refine Mix.price_window basicCut hs hσ (m := 24) (by decide) (a := 9) (by norm_num) ?_ ?_
  · have h := log_ge_of_le_logLo (y := 9) (lo := 219/100) (by norm_num) (by decide +kernel)
    push_cast at h ⊢
    linarith only [h, Witness.Bounds.log_two_bounds.2]
  · have h := log_ge_of_le_logLo (y := 10/9) (lo := 1/10) (by norm_num) (by decide +kernel)
    push_cast at h
    rw [show (1:ℝ)+1/9 = 10/9 by norm_num]
    linarith


structure Input (σ : ℝ) : Prop where
  old : Dyadic.Input σ
  arch : Prices σ
  shift : Shift σ
  gain : 0.0532052 < coreGain σ
  afford : Affordable basicCut 0.1 σ

theorem exists_input : ∃ σ : ℝ, Input σ := by
  have hn : ∀ᶠ σ : ℝ in 𝓝[>] (1/16), σ < 6251/100000 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ)/16 < 6251/100000))
  obtain ⟨σ,⟨hs,_,hr,hc,hm,hg⟩,hσ,hf,hq,ha,hd,hl⟩ :=
    (scalar_near.and (hn.and (Dyadic.fees_near.and (Physical.near.and
      (near.and (shift_near.and core_near)))))).exists
  exact ⟨σ,⟨hs,hσ,hr,hc,hm,hg,hf,hq⟩,ha,hd,hl,affordable (by linarith) hσ⟩

end PositiveUnits.Uniform
