module

public import PositiveUnits.Orbit
public import PositiveUnits.Scale

/-!
# Averaging over the unit lattice

For each ideal class separately, inversion bounds the contribution of the
origin at small scales. Thus the weighted cost of an input representation
is controlled by the ordinary zero-removed Hecke theta of that class.
-/
@[expose] public section
noncomputable section
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open DedekindResidue MeasureTheory NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors Real ENNReal
namespace PositiveUnits

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]

def box : Set (logSpace F) :=
  ZSpan.fundamentalDomain ((basisUnitLattice F).ofZLatticeBasis ℝ)

def ray (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ u : logSpace F, ENNReal.ofReal (gaussTerm F s u (embeddingCoords F 1))

def rep (C : ClassGroup (𝓞 F)) : NZ F := (ClassGroup.mk0_surjective C).choose
def scale (C : ClassGroup (𝓞 F)) : ℝ := (idealNormR F (classRep F C))⁻¹ ^ 2 * heckeBeta F
def zeroTerm : ℝ := (torsionOrder F : ℝ)⁻¹ * unitBoxVol F
def dev (C : ClassGroup (𝓞 F)) (t : ℝ) : ℝ := heckeGClass F C t - zeroTerm F

theorem rep_class (C : ClassGroup (𝓞 F)) : ClassGroup.mk0 (rep F C) = C :=
  (ClassGroup.mk0_surjective C).choose_spec

theorem scale_pos (C : ClassGroup (𝓞 F)) : 0 < scale F C := by
  unfold scale
  have := idealNormR_pos F (classRep F C)
  have := heckeBeta_pos F
  positivity

theorem scale_eq (C : ClassGroup (𝓞 F)) :
    scale F C = (Ideal.absNorm (rep F C).val : ℝ)⁻¹ ^ 2 * heckeBeta F := by
  have h : idealNormR F (classRep F C) = (Ideal.absNorm (rep F C).val : ℝ) := by
    rw [idealNormR]
    change ((FractionalIdeal.absNorm
      ((rep F C).val : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = _
    rw [FractionalIdeal.coeIdeal_absNorm]
    norm_cast
  rw [scale, h]

theorem box_volume : volume (box F) = ENNReal.ofReal (unitBoxVol F) := by
  have h := setLIntegral_box_swap F (fun _ => (1 : ℝ≥0∞)) (fun _ _ _ => rfl)
  simp only [setLIntegral_one] at h
  rw [unitBoxVol, ENNReal.ofReal_toReal (ne_top_of_lt
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top), h]
  rfl

theorem box_tail (C : ClassGroup (𝓞 F)) (w : RealPlace F) {t : ℝ} (ht : 0 < t) :
    (∫⁻ u in box F, ENNReal.ofReal (heckeTheta F (classRep F C)
        (heckeWeights F (scale F C * t) u) - 1)) =
      ENNReal.ofReal (2 * dev F C t) := by
  have hv := (scale_pos F C).trans_le le_rfl
  have h := ofReal_heckeG_sub_const F (classRep F C) (mul_pos hv ht)
  have hswap := setLIntegral_box_swap F (fun u =>
    ENNReal.ofReal (heckeTheta F (classRep F C)
      (heckeWeights F (scale F C * t) u) - 1)) (by
      intro l hl u
      obtain ⟨b, -, hb⟩ := Submodule.mem_map.mp hl
      rw [add_comm, ← hb]
      rw [show ((logEmbedding F).toIntLinearMap b : logSpace F) =
        logEmbedding F (Additive.ofMul (Additive.toMul b)) from rfl]
      rw [heckeTheta_heckeWeights_periodic])
  rw [hswap] at h
  have hw := UnitDistance.RelativeUnits.torsionOrder_eq_two (embedding_of_isReal w.2)
  change ENNReal.ofReal (dev F C t) = ENNReal.ofReal ((torsionOrder F : ℝ)⁻¹) * _ at h
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), h, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), hw]
  norm_num [box]

theorem dev_payment (C : ClassGroup (𝓞 F)) (w : RealPlace F)
    {R t : ℝ} (hR : 1 ≤ R) (ht : 0 < t) :
    low t R * unitBoxVol F + 4 * R * t ^ (7/16 : ℝ) * (2 * dev F C t) ≤
      16 * R * t ^ (7/16 : ℝ) * dev F C t := by
  have hw : unitBoxVol F = 2 * zeroTerm F := by
    rw [zeroTerm, UnitDistance.RelativeUnits.torsionOrder_eq_two (embedding_of_isReal w.2)]
    push_cast
    ring
  have hd : 0 ≤ dev F C t := heckeGClass_dev_nonneg F C ht
  have hz : 0 ≤ zeroTerm F := by linarith [unitBoxVol_pos F]
  have hi : zeroTerm F ≤ Real.sqrt t * (dev F C t + zeroTerm F) := by
    have hi := heckeGClass_inversion F C (one_div_pos.mpr ht)
    rw [one_div_one_div, Real.sqrt_div (by norm_num), Real.sqrt_one] at hi
    unfold dev
    rw [sub_add_cancel, hi, ← mul_assoc, mul_one_div, div_self (Real.sqrt_pos.mpr ht).ne',
      one_mul]
    exact sub_nonneg.mp (heckeGClass_dev_nonneg F _ (one_div_pos.mpr ht))
  rw [hw]
  linarith [pay_constant hz hd ht (zero_le_one.trans hR) hi]

theorem gauss_eq (c : InfinitePlace F → ℝ) (v : EuclideanSpace ℝ (index F)) :
    gauss (placeWeights F c) v =
      Real.exp (-π * ∑ i, placeWeights F c i * (v i)^2) := by
  simp only [gauss, energy, neg_mul]

variable {F} {S I : Type} [Fintype S] [Fintype I]
variable {P : S → Place F} {e : I → S → ℕ}

def packet (P : S → Place F) (e : I → S → ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑ i, ray F (heckeBeta F * (Ideal.absNorm (marked P (e i)).val : ℝ)^2 * t)

theorem unfold_packet_eq (C : ClassGroup (𝓞 F)) (A : Seeds P (rep F C) e)
    (w : RealPlace F) {t : ℝ} (ht : 0 < t) :
    packet P e t = ∫⁻ u in box F, ∑' p : I × Grid F, ENNReal.ofReal
      (gauss (placeWeights F (heckeWeights F (scale F C * t) u)) (A.vec w p).val) := by
  rw [lintegral_tsum (fun p => ?_)]
  swap
  · simp only [gauss_eq]
    exact (ENNReal.continuous_ofReal.comp
      (continuous_gaussTerm F (scale F C * t) (A.vec w p).val)).aemeasurable
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := lintegral_gaussTerm_eq_norm_scaled F
    (RingOfIntegers.coe_injective.ne (A.nz i)) (mul_pos (scale_pos F C) ht).le
  rw [A.norm_x, scale_eq] at he
  have hn : (Ideal.absNorm (rep F C).val : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors (rep F C))).ne'
  rw [show ((Ideal.absNorm (marked P (e i)).val : ℝ) * Ideal.absNorm (rep F C).val)^2 *
      ((Ideal.absNorm (rep F C).val : ℝ)⁻¹ ^ 2 * heckeBeta F * t) =
      heckeBeta F * (Ideal.absNorm (marked P (e i)).val : ℝ)^2 * t by field_simp] at he
  rw [← scale_eq] at he
  unfold ray
  rw [← he, lintegral_eq_tsum_box_shift F (fun u => ENNReal.ofReal
    (gaussTerm F (scale F C * t) u (embeddingCoords F (A.x i : F))))]
  refine tsum_congr fun n => ?_
  simp only [Seeds.gauss_vec, unitProd, box]

theorem unfold_packet (C : ClassGroup (𝓞 F)) (A : Seeds P (rep F C) e)
    (w : RealPlace F) {t : ℝ} (ht : 0 < t) :
    packet P e t ≤ ∫⁻ u in box F, ∑' p : I × Grid F, ENNReal.ofReal
      (gauss (placeWeights F (heckeWeights F (scale F C * t) u)) (A.vec w p).val) := by
  exact (unfold_packet_eq C A w ht).le

theorem packet_le (C : ClassGroup (𝓞 F)) (A : Seeds P (rep F C) e)
    (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {t R : ℝ} (ht : 0 < t) (hR : 1 ≤ R)
    (h : ¬Many 8 (rank F + Fintype.card S + 1) (R ^ 8)) :
    packet P e t ≤ ENNReal.ofReal (16 * R * t ^ (7/16 : ℝ) * dev F C t) := by
  have hr : 0 < R := by linarith
  have hd : 0 ≤ dev F C t := heckeGClass_dev_nonneg F C ht
  have ha (u : logSpace F) (i : index F) :
      0 < placeWeights F (heckeWeights F (scale F C * t) u) i := by
    rcases i with w | ⟨w,j⟩ <;> exact heckeWeights_pos F (mul_pos (scale_pos F C) ht) _ _
  have hθ (u : logSpace F) :
      theta (idealZLattice F (FractionalIdeal.mk0 F (rep F C)))
        (placeWeights F (heckeWeights F (scale F C * t) u)) =
      heckeTheta F (classRep F C) (heckeWeights F (scale F C * t) u) := by
    unfold theta heckeTheta
    exact tsum_congr fun v => gauss_eq _ _ _
  refine (unfold_packet C A w ht).trans ?_
  refine le_trans (lintegral_mono (g := fun u =>
    ENNReal.ofReal (low t R) + ENNReal.ofReal (4 * R * t ^ (7/16 : ℝ)) *
      ENNReal.ofReal (heckeTheta F (classRep F C) (heckeWeights F (scale F C * t) u) - 1))
    fun u => ?_)
    (le_trans ?_ (ENNReal.ofReal_le_ofReal (dev_payment F C w hR ht)))
  · have hb := grid_bound (ha u) (A.admissible w hp he) ht hR h
    rw [hθ] at hb
    exact hb
  · rw [lintegral_add_left measurable_const, setLIntegral_const, box_volume,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, box_tail F C w ht,
      ENNReal.ofReal_add (mul_nonneg (low_nonneg ht hr.le) (unitBoxVol_pos F).le)
        (by positivity), ENNReal.ofReal_mul (low_nonneg ht hr.le),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * R * t ^ (7/16 : ℝ))]

end PositiveUnits
