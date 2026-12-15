module

public import PositiveUnits.FourierKernel

/-!
# A weighted sixteenth moment

Use two different variances in the first and sixteenth moments.
A third Gaussian absorbs the cost of the change of variance. The
pointwise inequality below is Young's inequality at integer powers.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real MeasureTheory
open scoped Real Classical

namespace PositiveUnits.Moment

private theorem young (x y : ℝ) :
    16 * y^15 * x ≤ x^16 + 15 * y^16 := by
  have e : x^16 + 15 * y^16 - 16 * y^15 * x =
      (x^8 - y^8)^2 + 2*(y^4*(x^4-y^4))^2 + 4*(y^6*(x^2-y^2))^2 +
        8*(y^7*(x-y))^2 := by ring
  rw [← sub_nonneg, e]
  positivity

variable {ι : Type*} [Fintype ι]

private theorem compare_point (c : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (z : ℂ) (ξ : Vec ι) :
    16*a^15 * (test c 2 ξ * z.re) ≤
      test c (1/128) ξ * ‖z‖^16 + 15*a^16 * test c (4095/1920) ξ := by
  let b := exp (255/1920 * energy (fun i => (c i)⁻¹) ξ)
  have e : test c 2 ξ = b * test c (4095/1920) ξ := by
    unfold b
    rw [test_exp, test_exp, ← exp_add]
    congr 1
    ring
  have e' : test c (1/128) ξ = b^16 * test c (4095/1920) ξ := by
    unfold b
    rw [test_exp, test_exp, ← exp_nat_mul, ← exp_add]
    push_cast
    congr 1
    ring
  have hp := test_pos c 2 ξ
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hp.le) (by positivity : 0 ≤ 16*a^15)).trans ?_
  have h := mul_le_mul_of_nonneg_right (young (b * ‖z‖) a) (test_pos c (4095/1920) ξ).le
  rw [e,e']
  linarith only [h]

theorem test_lower_le {c : ι → ℝ} (hc : ∀ i, 0 < c i) (f energyBound : Vec ι → ℝ)
    (hfg : ∀ ξ, (max (f ξ) 0)^16 ≤ energyBound ξ)
    (hi : Integrable fun ξ => test c 2 ξ * f ξ)
    (hj : Integrable fun ξ => test c (1/128) ξ * energyBound ξ)
    (hp : 0 ≤ ∫ ξ, test c 2 ξ * f ξ) :
    (∫ ξ, test c 2 ξ * f ξ)^16 ≤
      (∫ ξ, test c (1/128) ξ * energyBound ξ) * (mass c (4095/1920))^15 := by
  let z := ∫ ξ, test c 2 ξ * f ξ
  let g := mass c (4095/1920)
  let a := z / g
  have hg : 0 < g := mass_pos hc (by norm_num)
  have ha : 0 ≤ a := div_nonneg hp hg.le
  obtain ⟨hk,he⟩ := test_integral hc (by norm_num : (0:ℝ) < 4095/1920)
  have h := integral_mono (hi.const_mul (16*a^15)) (hj.add (hk.const_mul (15*a^16)))
    (fun ξ => by
      have h₁ := compare_point c ha (↑(max (f ξ) 0)) ξ
      rw [Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
        at h₁
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (test_pos c 2 ξ).le)
        (by positivity : 0 ≤ 16*a^15)).trans (h₁.trans (add_le_add
          (mul_le_mul_of_nonneg_left (hfg ξ) (test_pos c _ ξ).le) le_rfl)))
  simp only [Pi.add_apply] at h
  rw [integral_add hj (hk.const_mul (15*a^16)), integral_const_mul,
    integral_const_mul, he] at h
  have hza : z = a * g := (div_mul_cancel₀ _ hg.ne').symm
  change 16*a^15*z ≤ _ + 15*a^16*g at h
  change z^16 ≤ _
  rw [hza] at h ⊢
  have h' : a^16 * g ≤ (∫ ξ, test c (1/128) ξ * energyBound ξ) := by linarith only [h]
  exact (show (a*g)^16 = a^16*g*g^15 by ring).trans_le
    (mul_le_mul_of_nonneg_right h' (pow_nonneg hg.le _))

theorem test_lower {c : ι → ℝ} (hc : ∀ i, 0 < c i) (f : Vec ι → ℂ)
    (hi : Integrable fun ξ => test c 2 ξ * (f ξ).re)
    (hj : Integrable fun ξ => test c (1/128) ξ * ‖f ξ‖^16)
    (hp : 0 ≤ ∫ ξ, test c 2 ξ * (f ξ).re) :
    (∫ ξ, test c 2 ξ * (f ξ).re)^16 ≤
      (∫ ξ, test c (1/128) ξ * ‖f ξ‖^16) * (mass c (4095/1920))^15 := by
  apply test_lower_le hc (fun ξ => (f ξ).re) (fun ξ => ‖f ξ‖^16) _ hi hj hp
  exact fun ξ => pow_le_pow_left₀ (le_max_right _ _)
    (max_le (Complex.re_le_norm _) (norm_nonneg _)) _

/-- The loss in the moment before changing variables in the Mellin integral. -/
def K : ℝ := (√2)^16 / (√(1/128) * (√(4095/1920))^15)

theorem K_pos : 0 < K := by unfold K; positivity

private theorem mass_eq {c : ι → ℝ} (hc : ∀ i, 0 < c i) {r : ℝ} (hr : 0 < r) :
    mass c r = √(∏ i, c i) / (√r)^Fintype.card ι := by
  have h : √(r ^ Fintype.card ι) = (√r) ^ Fintype.card ι := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), pow_right_comm,
      Real.sq_sqrt hr.le]
  rw [mass, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    sqrt_div' _ (Finset.prod_nonneg fun i _ => (hc i).le), h, inv_div]

theorem masses {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    mass c (1/128) * mass c (4095/1920)^15 = mass c 2 ^ 16 * K ^ Fintype.card ι := by
  rw [mass_eq hc (by norm_num), mass_eq hc (by norm_num), mass_eq hc (by norm_num)]
  rw [K, div_pow, div_pow, pow_right_comm _ _ 15, pow_right_comm _ _ 16,
    div_pow, mul_pow]
  field_simp

theorem K_bound : log K < 22904/10000 := by
  have he : K^2 = (2:ℝ)^23 * (1920/4095)^15 := by
    rw [K, div_pow, mul_pow, pow_right_comm _ 16 2, pow_right_comm _ 15 2,
      sq_sqrt (by norm_num), sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
    norm_num
  -- Bound by the radius via a finite lower sum for exp.
  have hb : K^2 < exp (2*(22904/10000)) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2*(22904/10000)) 16)
    rw [he]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [← exp_log K_pos, ← exp_nat_mul, exp_lt_exp] at hb
  push_cast at hb
  linarith

end PositiveUnits.Moment
