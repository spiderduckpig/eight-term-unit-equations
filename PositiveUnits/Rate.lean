module

public import PositiveUnits.Euler
public import PositiveUnits.Net
public import UnitDistance.ConjugatePrimePairs

/-!
# The logarithmic comparison in a single field

The sum over individual prime ideals is written as a sum over norms.
Each prime pays its contribution to rank and to the zeta factor. The
one extra generator for normalizing the sum is included in the rank.
-/
@[expose] public section
noncomputable section
open NumberField NumberField.Units NumberField.InfinitePlace Real
open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower DedekindResidue
open scoped Classical nonZeroDivisors
namespace PositiveUnits

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F]

def deg : ℝ := Module.finrank ℚ F

theorem deg_pos : 0 < deg F := by
  exact Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := F))

theorem deg_eq : deg F = (nrRealPlaces F : ℝ) + 2 * nrComplexPlaces F := by
  unfold deg
  exact_mod_cast (card_add_two_mul_card_eq_rank F).symm

theorem log_arch {σ : ℝ} (hs : 0 < σ) :
    log (archFactor F σ) =
      (nrRealPlaces F : ℝ) * (-σ * log π + log (Gamma σ)) +
      (nrComplexPlaces F : ℝ) * (-(2*σ) * log π + log (Gamma (2*σ))) := by
  let f (w : InfinitePlace F) := π ^ (-((mult w : ℝ) * σ)) * Gamma ((mult w : ℝ) * σ)
  have hf (w : InfinitePlace F) : 0 < f w := by
    refine mul_pos (by positivity) (Gamma_pos_of_pos ?_)
    have := mult_pos (w := w)
    positivity
  have hreal (w : {w : InfinitePlace F // IsReal w}) :
      log (f w) = -σ * log π + log (Gamma σ) := by
    simp only [f, mult, ite_eq_left w.property, Nat.cast_one, one_mul,
      log_mul (Real.rpow_pos_of_pos pi_pos _).ne' (Gamma_pos_of_pos hs).ne', log_rpow pi_pos]
  have hcplx (w : {w : InfinitePlace F // ¬ IsReal w}) :
      log (f w) = -(2*σ) * log π + log (Gamma (2*σ)) := by
    simp only [f, mult, ite_eq_right w.property, Nat.cast_ofNat,
      log_mul (Real.rpow_pos_of_pos pi_pos _).ne' (Gamma_pos_of_pos
        (show 0 < 2 * σ by positivity)).ne', log_rpow pi_pos]
  have he : Fintype.card {w : InfinitePlace F // ¬ IsReal w} = nrComplexPlaces F :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => not_isReal_iff_isComplex)
  change log (∏ w, f w) = _
  rw [log_prod (fun w _ => (hf w).ne'), ← Fintype.sum_subtype_add_sum_subtype IsReal]
  simp only [hreal, hcplx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he]

theorem log_factor (σ : ℝ) (hs : 0 < σ) :
    log (factor F σ) =
      -σ * (2 * nrComplexPlaces F * log 2 - deg F * log (rootDiscriminant F)) +
      (log (heckeJacobian F : ℝ) + log (archFactor F σ)) := by
  have hj : 0 < (heckeJacobian F : ℝ) := by exact_mod_cast heckeJacobian_pos F
  have hβ : log (heckeBeta F) = 2 * nrComplexPlaces F * log 2 -
      deg F * log (rootDiscriminant F) := by
    change log ((4 : ℝ) ^ nrComplexPlaces F / absoluteDiscriminant F) = _
    rw [log_div (by positivity) (absoluteDiscriminant_pos F).ne', log_pow,
      show (4:ℝ) = 2^2 by norm_num, log_pow, tv_log_rootDiscriminant,
      show (Module.finrank ℚ F : ℝ) = deg F from rfl, mul_div_cancel₀ _ (deg_pos F).ne']
    push_cast
    ring
  rw [factor, log_mul (rpow_pos_of_pos (heckeBeta_pos F) _).ne'
      (mul_pos hj (arch_pos F hs)).ne', log_rpow (heckeBeta_pos F), hβ,
      log_mul hj.ne' (arch_pos F hs).ne']

theorem log_ratio {σ : ℝ} (hs : 0 < σ) :
    log (factor F σ) - log (factor F (σ+7/16)) =
      (nrRealPlaces F : ℝ) * realGain σ + (nrComplexPlaces F : ℝ) * complexGain σ -
      deg F * (7/16) * log (rootDiscriminant F) := by
  rw [log_factor F σ hs, log_factor F _ (by positivity), log_arch F hs,
    log_arch F (by positivity), deg_eq]
  unfold realGain complexGain
  ring

variable (W : Cutoff)

/-- Mark every prime in the chosen norm window. -/
abbrev Blocks := Σ n : ↥(window W), PrimeNormFiber F (n.val+2)

def marks (p : Blocks F W) : Place F := p.2.val

theorem marks_inj : Function.Injective (marks F W) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  change p.val = q.val at h
  have hij : i = j := Subtype.ext (Nat.add_right_cancel
    (p.property.symm.trans ((congrArg (fun P : Place F => Ideal.absNorm P.asIdeal) h).trans
      q.property)))
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext h)

def slots : ℕ := rank F + Fintype.card (Blocks F W) + 1

theorem slots_ge : Module.finrank ℚ F ≤ 2 * slots F W := by
  have h1 := card_add_two_mul_card_eq_rank F
  have h2 := card_eq_nrRealPlaces_add_nrComplexPlaces F
  unfold slots rank
  omega

structure Profile : Prop where
  realPlace : 0 < nrRealPlaces F
  complex : 49999999 / 100000000 * deg F ≤ (nrComplexPlaces F : ℝ)
  disc : log (rootDiscriminant F) ≤ Witness.logRD
  lower : ∀ i : Fin 4, baseWeight i ≤ normalizedPrimeNormCount F (Witness.primeNorm i)

theorem count_mul (q : ℕ) :
    (primeNormCount F q : ℝ) = normalizedPrimeNormCount F q * deg F :=
  (div_mul_cancel₀ _ (deg_pos F).ne').symm

theorem log_marked {σ : ℝ} (hs : 0 < σ) :
    log (euler (marks F W) σ) =
      (∑ n ∈ window W, normalizedPrimeNormCount F (n+2) * gain σ (n+2)) * deg F := by
  rw [log_euler _ hs, Fintype.sum_sigma, ← Finset.sum_attach (window W), Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he (v : PrimeNormFiber F (n.val+2)) :
      gain σ (Ideal.absNorm (marks F W ⟨n,v⟩).asIdeal) = gain σ (n.val+2) :=
    congrArg (gain σ) v.property
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  change (primeNormCount F (n.val+2) : ℝ) * gain σ (n.val+2) = _
  rw [count_mul]
  ring

variable {F} (p : Profile F)
include p

theorem slots_eq : (slots F W : ℝ) =
    (nrRealPlaces F : ℝ) + nrComplexPlaces F +
      (∑ n ∈ window W, normalizedPrimeNormCount F (n+2)) * deg F := by
  have hplaces : rank F + 1 = nrRealPlaces F + nrComplexPlaces F := by
    unfold rank
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    have := p.realPlace
    omega
  have hs : slots F W = nrRealPlaces F + nrComplexPlaces F +
      (∑ n ∈ window W, primeNormCount F (n+2)) := by
    rw [slots, add_right_comm, hplaces, Fintype.card_sigma, ← Finset.sum_attach (window W)]
    simp only [primeNormCount, Nat.card_eq_fintype_card]
    rfl
  rw [hs]
  push_cast
  rw [Finset.sum_mul]
  simp only [count_mul]

theorem contribution {l σ s : ℝ} (hl0 : 0 ≤ l) (hl : Affordable W l σ)
    (h0 : 0 < σ) (hσ : σ < 1/12) (hs : 1 < s) :
    (primeGain σ - 3044321/10^9 - l * baseDensity -
      l * (50000001 / 100000000)) * deg F ≤
      log (euler (marks F W) σ) - l * slots F W - windowCost F W s * deg F := by
  have he : log (euler (marks F W) σ) - l * slots F W - windowCost F W s * deg F =
      (∑ n ∈ window W, normalizedPrimeNormCount F (n+2) * profit l σ s (n+2)) * deg F -
      l * (nrRealPlaces F + (nrComplexPlaces F : ℝ)) := by
    rw [log_marked F W h0, slots_eq W p]
    simp only [profit, windowCost, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [he]
  have h := mul_le_mul_of_nonneg_right (window_lower F W p.lower hl h0 hσ hs) (deg_pos F).le
  have hp : nrRealPlaces F + (nrComplexPlaces F : ℝ) ≤ 50000001 / 100000000 * deg F := by
    linarith only [deg_eq F, p.complex]
  linarith only [h, mul_le_mul_of_nonneg_left hp hl0]

theorem of_estimate_with (P : (Fin 8 → ℝ) → Prop) {σ l a δ z : ℝ} (hs : 1/16 < σ) (hσ : σ < 1/12)
    (hr : 0 < realGain σ) (hc : 0 < complexGain σ) (hm : 1/50000 < margin σ)
    (hd : 1000000 ≤ deg F)
    (hz : log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re / deg F -
      windowCost F W (2*(σ+7/16)) < z)
    (hl0 : 0 ≤ l) (hl : Affordable W l σ) (ha : 0 < a) (hb : log a ≤ 8*l)
    (hδ : (l-price) * (50000001 / 100000000 + baseDensity) + (z - 6/10^6) ≤ δ)
    (h : ∀ (_w : RealPlace F) (R : ℝ), 1 ≤ R → R = exp (l * slots F W) →
      ¬ManyWith P (slots F W) (R^8) →
      log (factor F σ) + log (euler (marks F W) σ) + δ * deg F ≤
        16 + log R + log (factor F (σ+7/16)) +
          log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re) :
    ManyWith P (slots F W) (a ^ slots F W) := by
  let R := exp (l * slots F W)
  have hR : 1 ≤ R := one_le_exp_iff.mpr (mul_nonneg hl0 (Nat.cast_nonneg _))
  have hs0 : 0 < σ := by linarith
  have ht : 1 < 2 * (σ + 7/16) := by linarith
  have hbase : a ^ slots F W ≤ R ^ 8 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_pow, show log R = l * slots F W from log_exp _]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (slots F W))]
  suffices hm' : ManyWith P (slots F W) (R^8) by
    exact hm'.mono hbase
  by_contra hn
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp p.realPlace
  have he := h w R hR rfl hn
  rw [show log R = l * slots F W from log_exp _] at he
  have hp := mul_lt_mul_of_pos_right hm (deg_pos F)
  unfold margin at hp
  linarith only [he, log_ratio F hs0, hp, (div_lt_iff₀ (deg_pos F)).mp (sub_lt_iff_lt_add.mp hz),
    contribution W p hl0 hl hs0 hσ ht, mul_le_mul_of_nonneg_right p.complex hc.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (nrRealPlaces F)) hr.le,
    mul_le_mul_of_nonneg_left p.disc (deg_pos F).le, hd,
    mul_le_mul_of_nonneg_right hδ (deg_pos F).le]

theorem of_estimate {σ l a δ z : ℝ} (hs : 1/16 < σ) (hσ : σ < 1/12)
    (hr : 0 < realGain σ) (hc : 0 < complexGain σ) (hm : 1/50000 < margin σ)
    (hd : 1000000 ≤ deg F)
    (hz : log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re / deg F -
      windowCost F W (2*(σ+7/16)) < z)
    (hl0 : 0 ≤ l) (hl : Affordable W l σ) (ha : 0 < a) (hb : log a ≤ 8*l)
    (hδ : (l-price) * (50000001 / 100000000 + baseDensity) + (z - 6/10^6) ≤ δ)
    (h : ∀ (_w : RealPlace F) (R : ℝ), 1 ≤ R → ¬Many 8 (slots F W) (R^8) →
      log (factor F σ) + log (euler (marks F W) σ) + δ * deg F ≤
        16 + log R + log (factor F (σ+7/16)) +
          log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re) :
    Many 8 (slots F W) (a ^ slots F W) := by
  exact of_estimate_with W p (fun _ => True) hs hσ hr hc hm hd hz hl0 hl ha hb hδ
    (fun w R hR _ => h w R hR)

theorem of_profile {σ : ℝ} (hs : 1/16 < σ) (hσ : σ < 1/12)
    (hr : 0 < realGain σ) (hc : 0 < complexGain σ) (hm : 1/50000 < margin σ)
    (hd : 1000000 ≤ deg F)
    (hz : log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re / deg F -
      windowCost F basicCut (2*(σ+7/16)) < 6/10^6) :
    Many 8 (slots F basicCut) (((1321:ℝ)/1000) ^ slots F basicCut) := by
  refine of_estimate basicCut p hs hσ hr hc hm hd hz (l := price) (δ := 0)
    (by norm_num [price]) (affordable_basic (by norm_num [price]) (by linarith) hσ) (by norm_num) (by
      unfold price; linarith [base_log]) (by simp) ?_
  intro w R hR hn
  have hs0 : 0 < σ := by linarith
  have ht : 1 < 2 * (σ + 7/16) := by linarith
  have he := euler_bound (marks F basicCut) w (marks_inj F basicCut) hR hn hs0 ht rfl
  have ha := factor_pos F hs0
  have hb := factor_pos F (show 0 < σ + 7/16 by linarith)
  have heul := euler_pos (marks F basicCut) hs0
  have hr0 : 0 < R := by linarith
  have hζ : 0 < (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re := by
    by_contra! hbad
    exact (not_lt_of_ge (he.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hb.le hbad)))) (mul_pos ha heul)
  have hl := Real.log_le_log (mul_pos ha heul) he
  rw [log_mul ha.ne' heul.ne', log_mul (by positivity) (mul_pos hb hζ).ne',
    log_mul (by norm_num) hr0.ne', log_mul hb.ne' hζ.ne'] at hl
  linarith only [hl, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

end PositiveUnits
