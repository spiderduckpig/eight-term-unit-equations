module

public import PositiveUnits.Scalar
public import PositiveUnits.Zeta

/-!
# Local estimates for picking a prescribed number of primes

At five right endpoints bound the gain below. Also keep an upper bound
for the two small contributions to the original four-norm coefficient.
Use continuity once, before passing to arbitrarily large degrees.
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

namespace PositiveUnits.Dyadic

def cutoff : Cutoff := ⟨2402,by decide⟩
def base : ℝ := 0.4745

structure Fees (σ : ℝ) : Prop where
  at4 : 1.8 ≤ gain σ 4
  at64 : 0.89 ≤ gain σ 64
  at1000 : 0.54 ≤ gain σ 1000
  at2000 : 0.485 ≤ gain σ 2000
  at2401 : 0.4746 ≤ gain σ 2401
  seven : gain σ 2401 ≤ 0.4748
  two : gain σ 256 ≤ 0.694

/-- The local calculation is the eighth-power comparison of Scalar. -/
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

private theorem cont_gain (q : ℕ) (hq : 1 < q) :
    ContinuousAt (fun σ => gain σ q) (1/16) := by
  have hr : ContinuousAt (fun σ => ratio σ q) (1/16) := by
    have hp : (q : ℝ) ≠ 0 := by positivity
    unfold ratio
    fun_prop
  exact ((continuousAt_const.sub hr).log
    (sub_pos.mpr (ratio_bounds (by norm_num : (0:ℝ) < 1/16) hq).2).ne').neg


private theorem lower_near {q : ℕ} (hq : 1 < q) (a y : ℚ)
    (ha : 0 < a) (ha' : a < 1) (hp : a^8 * q ≤ 1) (hb : logHi (1-a) < -y) :
    ∀ᶠ σ : ℝ in 𝓝[>] (1/16), (y : ℝ) ≤ gain σ q := by
  have ht := gain_lower hq a (-logHi (1-a)) ha ha' hp (by rw [neg_neg])
  have hc : (y:ℝ) < gain (1/16) q := lt_of_lt_of_le
    (by exact_mod_cast (show y < -logHi (1-a) by linarith only [hb])) ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((cont_gain q hq) (lt_mem_nhds hc))] with σ h
  exact le_of_lt h

private theorem upper_near {q : ℕ} (hq : 1 < q) (a y : ℚ)
    (ha : 0 < a) (ha' : a < 1) (hp : 1 ≤ a^8 * q) (hb : -y < logLo (1-a)) :
    ∀ᶠ σ : ℝ in 𝓝[>] (1/16), gain σ q ≤ y := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hr := ratio_bounds (by norm_num : (0:ℝ) < 1/16) hq
  have hap : 1 ≤ (a : ℝ)^8 * q := by exact_mod_cast hp
  have he : ratio (1/16) q ^ 8 = (q:ℝ)⁻¹ := by
    rw [ratio, ← Real.rpow_mul_natCast hq'.le]
    norm_num [Real.rpow_neg_one]
  have hl : ratio (1/16) q ≤ (a:ℝ) := by
    apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide) (by positivity)
    rw [he,inv_le_iff_one_le_mul₀ hq']
    exact hap
  have hc : gain (1/16) q < (y:ℝ) := by
    have hd := (log_bounds (sub_pos.mpr ha')).1
    have hi : -(y:ℝ) < (logLo (1-a):ℝ) := by exact_mod_cast hb
    push_cast at hd
    have hz : 0 < 1 - (a:ℝ) := sub_pos.mpr (by exact_mod_cast ha')
    unfold gain
    linarith only [hi,hd,Real.log_le_log hz (sub_le_sub_left hl 1)]
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((cont_gain q hq) (gt_mem_nhds hc))] with σ h
  exact le_of_lt h

theorem fees_near : ∀ᶠ σ : ℝ in 𝓝[>] (1/16), Fees σ := by
  have h0 := lower_near (q:=4) (by decide) (84/100) (18/10)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h1 := lower_near (q:=64) (by decide) (594/1000) (89/100)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h2 := lower_near (q:=1000) (by decide) (421/1000) (54/100)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h3 := lower_near (q:=2000) (by decide) (386/1000) (485/1000)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h4 := lower_near (q:=2401) (by decide) (3779/10000) (4746/10000)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h5 := upper_near (q:=2401) (by decide) (37797/100000) (4748/10000)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h6 := upper_near (q:=256) (by decide) (1/2) (694/1000)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  filter_upwards [h0,h1,h2,h3,h4,h5,h6] with σ h₀ h₁ h₂ h₃ h₄ h₅ h₆
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  constructor <;> linarith

theorem gain_mono {q n : ℕ} {σ : ℝ} (hs : 0 < σ) (hq : 1 < q) (hn : q ≤ n) :
    gain σ n ≤ gain σ q := by
  have hp := ratio_bounds hs hq
  apply neg_le_neg
  refine Real.log_le_log (sub_pos.mpr hp.2) (sub_le_sub_left ?_ _)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hn) (by linarith)

theorem min_gain {q : ℕ} {σ : ℝ} (fees : Fees σ) (hs : 0 < σ)
    (hq : 1 < q) (hu : q < cutoff.bound) : base ≤ gain σ q := by
  change q < 2402 at hu
  exact le_trans (by norm_num [base]) (fees.at2401.trans (gain_mono hs hq (by omega)))

end PositiveUnits.Dyadic
