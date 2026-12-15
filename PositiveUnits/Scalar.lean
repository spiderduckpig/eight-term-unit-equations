module

public import PositiveUnits.Ratio
public import PositiveUnits.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import UnitDistance.MixedTower.Numerics.LogConstants

/-!
# A strict margin to the right of the critical Mellin parameter

Only the endpoint σ = 1/16 is evaluated numerically. The zeta estimate
holds at *each fixed* s > 1. Continuity lets us choose a common s before
passing to large degrees, without assuming uniform convergence in the field.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open UnitDistance.Sqrt241.Numerics UnitDistance.MixedTower
namespace PositiveUnits

set_option maxHeartbeats 1800000

def realGain (σ : ℝ) :=
  7 / 16 * log π + log (Gamma σ) - log (Gamma (σ + 7/16))

def complexGain (σ : ℝ) :=
  7 / 8 * (log 2 + log π) + log (Gamma (2*σ)) - log (Gamma (2*(σ + 7/16)))

def primeGain (σ : ℝ) :=
  gain σ 81 / 32 + gain σ 25 / 16 + gain σ 2401 / 4 + 5 * gain σ 256 / 32768

def price : ℝ := 348 / 10000

def baseDensity : ℝ := 1/32 + 1/16 + 1/4 + 5/32768

def margin (σ : ℝ) :=
  49999999 / 100000000 * complexGain σ + primeGain σ -
    7 / 16 * Witness.logRD - 3044321 / 10^9 - 6 / 10^6 -
    price * (50000001 / 100000000 + baseDensity)

private theorem gain_lower {q : ℕ} (hq : 1 < q) (a b : ℚ)
    (_ha : 0 < a) (ha' : a < 1) (hp : a^8 * q ≤ 1) (hb : logHi (1-a) ≤ -b) :
    (b : ℝ) ≤ gain (1/16) q := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hr := ratio_bounds (by norm_num : (0:ℝ) < 1/16) hq
  have hap : (a : ℝ)^8 * q ≤ 1 := by exact_mod_cast hp
  have he : ratio (1/16) q ^ 8 = (q:ℝ)⁻¹ := by
    rw [ratio, ← Real.rpow_mul_natCast hq'.le]
    norm_num [Real.rpow_neg_one]
  have hl : (a:ℝ) ≤ ratio (1/16) q := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h hr.1.le (by decide : (8:ℕ) ≠ 0)
    rw [he, inv_lt_iff_one_lt_mul₀ hq'] at h'
    nlinarith
  have ht := log_le_of_logHi_le (sub_pos.mpr ha') hb
  push_cast at ht
  unfold gain
  linarith [Real.log_le_log (sub_pos.mpr hr.2) (sub_le_sub_left hl 1)]

theorem prime_gain_lower : (2147613 : ℝ)/10000000 ≤ primeGain (1/16) := by
  have h3 := gain_lower (q := 81) (by decide) (5773502/10^7) (8612113/10^7)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h5 := gain_lower (q := 25) (by decide) (6687403/10^7) (11048526/10^7)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h7 := gain_lower (q := 2401) (by decide) (3779644/10^7) (4747579/10^7)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h2 := gain_lower (q := 256) (by decide) (1/2) (6931471/10^7)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h3 h5 h7 h2
  unfold primeGain
  linarith

theorem scalar_endpoint :
    0 < realGain (1/16) ∧ 0 < complexGain (1/16) ∧ 1/50000 < margin (1/16) := by
  have hx : 0 < realGain (1/16) := by
    rw [realGain, show (1:ℝ)/16 + 7/16 = 1/2 by norm_num]
    linarith [log_gamma_real, Witness.Bounds.log_pi_bounds.1]
  have hy : (362742:ℝ)/100000 < complexGain (1/16) := by
    rw [complexGain, show 2*((1:ℝ)/16) = 1/8 by norm_num,
      show 2*((1:ℝ)/16 + 7/16) = 1 by norm_num, Gamma_one, log_one]
    linarith [log_gamma_eighth, Witness.Bounds.log_pi_bounds.1,
      Witness.Bounds.log_two_bounds.1]
  refine ⟨hx, by linarith, ?_⟩
  unfold margin price baseDensity
  linarith [prime_gain_lower, Witness.Bounds.logRD_bounds.2]

private theorem cont_log_gamma {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun u => log (Gamma u)) x :=
  (Real.differentiableAt_Gamma (fun m => by
    linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.log (Gamma_pos_of_pos hx).ne'

private theorem cont_gain (q : ℕ) (hq : 1 < q) :
    ContinuousAt (fun σ => gain σ q) (1/16) := by
  have hr : ContinuousAt (fun σ => ratio σ q) (1/16) := by
    have hp : (q : ℝ) ≠ 0 := by positivity
    unfold ratio
    fun_prop
  exact ((continuousAt_const.sub hr).log
    (sub_pos.mpr (ratio_bounds (by norm_num : (0:ℝ) < 1/16) hq).2).ne').neg

theorem scalar_near :
    ∀ᶠ σ : ℝ in 𝓝[>] (1/16), 1/16 < σ ∧ σ < 1/12 ∧ 0 < realGain σ ∧
      0 < complexGain σ ∧ 1/50000 < margin σ ∧ 201927/100000 < log (Gamma (2*σ)) := by
  have hG (f : ℝ → ℝ) (hf : ContinuousAt f (1/16)) (hp : 0 < f (1/16)) :
      ContinuousAt (fun u => log (Gamma (f u))) (1/16) :=
    (cont_log_gamma hp).comp hf
  have ha : ContinuousAt realGain (1/16) := by
    apply ContinuousAt.sub
    · exact continuousAt_const.add (cont_log_gamma (by norm_num : (0:ℝ) < 1/16))
    · exact hG (fun x => x + 7/16) (by fun_prop) (by norm_num)
  have hb : ContinuousAt complexGain (1/16) := by
    apply ContinuousAt.sub
    · exact continuousAt_const.add (hG (fun x => 2*x) (by fun_prop) (by norm_num))
    · exact hG (fun x => 2*(x + 7/16)) (by fun_prop) (by norm_num)
  have hc : ContinuousAt primeGain (1/16) :=
    ((((cont_gain 81 (by decide)).div_const _).add
      ((cont_gain 25 (by decide)).div_const _)).add
      ((cont_gain 2401 (by decide)).div_const _)).add
      ((continuousAt_const.mul (cont_gain 256 (by decide))).div_const _)
  have hd : ContinuousAt margin (1/16) := by
    unfold margin
    fun_prop
  obtain ⟨ha0, hb0, hd0⟩ := scalar_endpoint
  have he := hG (fun x => 2*x) (by fun_prop) (by norm_num)
  have he0 : 201927/100000 < log (Gamma (2*((1:ℝ)/16))) := by
    rw [show 2*((1:ℝ)/16) = 1/8 by norm_num]
    linarith [log_gamma_eighth]
  filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ)/16 < 1/12)),
      mem_nhdsWithin_of_mem_nhds (ha (lt_mem_nhds ha0)),
      mem_nhdsWithin_of_mem_nhds (hb (lt_mem_nhds hb0)),
      mem_nhdsWithin_of_mem_nhds (hd (lt_mem_nhds hd0)),
      mem_nhdsWithin_of_mem_nhds (he (lt_mem_nhds he0))] with s hs hs' a b d e
  exact ⟨hs, hs', a, b, d, e⟩

theorem scalar_parameters :
    ∃ σ : ℝ, 1/16 < σ ∧ σ < 1/12 ∧ 0 < realGain σ ∧ 0 < complexGain σ ∧ 1/50000 < margin σ := by
  obtain ⟨σ,hs,hσ,hr,hc,hm,_⟩ := scalar_near.exists
  exact ⟨σ,hs,hσ,hr,hc,hm⟩

theorem base_log : log ((1321 : ℝ)/1000) ≤ 2784/10000 := by
  have h := log_le_of_logHi_le (y := 1321/1000) (hi := 2784/10000)
    (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

end PositiveUnits
