module

public import PositiveUnits.UniformGamma
public import PositiveUnits.Net

/-!
# Arithmetic margin for the four-frequency estimate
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

def coreGain (σ : ℝ) :=
  49999999/100000000 * complexGain σ - 7/16 * Witness.logRD +
    (primeGain σ - 3044321/10^9 - 6/10^6) +
    (σ * (7*log 2) + 0.170772 - 0.450277)

theorem core_endpoint : 0.0532052 < coreGain (1/16) := by
  rw [coreGain,complexGain,show (2:ℝ)*(1/16) = 1/8 by norm_num,
    show 2*((1:ℝ)/16 + 7/16) = 1 by norm_num,Gamma_one,log_one]
  linarith only [gamma_bound,prime_gain_lower,Witness.Bounds.logRD_bounds.2,
    Witness.Bounds.log_pi_bounds.1,Witness.Bounds.log_two_bounds.1]

private theorem cont_log_gamma {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun u => log (Gamma u)) x :=
  (Real.differentiableAt_Gamma (fun m => by
    linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.log (Gamma_pos_of_pos hx).ne'

theorem cont_gain (q : ℕ) (hq : 1 < q) :
    ContinuousAt (fun σ => gain σ q) (1/16) := by
  have hr : ContinuousAt (fun σ => ratio σ q) (1/16) := by
    have hp : (q : ℝ) ≠ 0 := by positivity
    unfold ratio
    fun_prop
  exact ((continuousAt_const.sub hr).log
    (sub_pos.mpr (ratio_bounds (by norm_num : (0:ℝ) < 1/16) hq).2).ne').neg

theorem core_near : ∀ᶠ σ : ℝ in 𝓝[>] (1/16), 0.0532052 < coreGain σ := by
  have hG (f : ℝ → ℝ) (hf : ContinuousAt f (1/16)) (hp : 0 < f (1/16)) :
      ContinuousAt (fun u => log (Gamma (f u))) (1/16) :=
    (cont_log_gamma hp).comp hf
  have hb : ContinuousAt complexGain (1/16) := by
    apply ContinuousAt.sub
    · exact continuousAt_const.add (hG (fun x => 2*x) (by fun_prop) (by norm_num))
    · exact hG (fun x => 2*(x + 7/16)) (by fun_prop) (by norm_num)
  have hc : ContinuousAt primeGain (1/16) :=
    ((((cont_gain 81 (by decide)).div_const _).add
      ((cont_gain 25 (by decide)).div_const _)).add
      ((cont_gain 2401 (by decide)).div_const _)).add
      ((continuousAt_const.mul (cont_gain 256 (by decide))).div_const _)
  have hd : ContinuousAt coreGain (1/16) := by
    unfold coreGain
    fun_prop
  exact mem_nhdsWithin_of_mem_nhds (hd (lt_mem_nhds core_endpoint))

end PositiveUnits.Uniform
