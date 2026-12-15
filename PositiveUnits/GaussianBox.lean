module

public import PositiveUnits.InsideBox
public import PositiveUnits.GoodGrid
public import PositiveUnits.MomentGrid

/-!
# Archimedean boxes for the retained points

Clipping gives a separate bound at every embedding. The product of
these bounds is controlled by the product of the Hecke weights. Its
dependence on the norm of the class representative is exactly linear.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.InfinitePlace NumberField.mixedEmbedding
open Real Finset DedekindResidue
open scoped Classical nonZeroDivisors

namespace PositiveUnits.Independent
open Moment

private theorem volume_numeric {d : ℕ} {t V N D G : ℝ}
    (hd : 10000000 ≤ (d:ℝ)) (ht : 0 < t) (hlt : t ≤ 1/4)
    (hN : 0 < N) (hD : 0 < D) (hD' : D ≤ 96^d) (hg : 1 ≤ G)
    (hv : V^2 * (N⁻¹ ^ 2 * (G/D) * (((128:ℝ)^d)⁻¹*t)) = (d:ℝ)^d) :
    V ≤ (65536 * width d t)^d * N := by
  have hd' : 0 < (d:ℝ) := by linarith
  have hg' : 0 < G := by linarith
  have hw := width_ge hd ht hlt
  have hw' : 0 < width d t := by linarith
  have hwt : width d t ^ d = (d:ℝ)^d / t := by
    rw [width,div_pow,← Real.rpow_mul_natCast ht.le, one_div,inv_mul_cancel₀ hd'.ne',
      Real.rpow_one]
  have he : V^2 = N^2 * ((D/G) * (128^d * width d t ^ d)) := by
    rw [hwt]
    field_simp at hv ⊢
    convert hv using 1
  apply le_of_sq_le_sq _ (by positivity)
  rw [he, mul_pow _ N, mul_comm _ (N^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg N)
  calc
    _ ≤ (96:ℝ)^d * (128^d * width d t ^ d) :=
      mul_le_mul_of_nonneg_right ((div_le_self hD.le hg).trans hD') (by positivity)
    _ = (96*128 * width d t)^d := by rw [← mul_assoc, ← mul_pow, ← mul_pow]
    _ ≤ (65536 * width d t)^d :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := le_self_pow₀ (one_le_pow₀ (by linarith : 1 ≤ 65536*width d t)) (by decide)

variable {F : Type} [Field F] [NumberField F]

def sideLength (c : InfinitePlace F → ℝ) (v : InfinitePlace F) :=
  Real.sqrt ((Module.finrank ℚ F:ℝ) / c v)

private theorem volume_identity (c : InfinitePlace F → ℝ) (hc : ∀ v, 0 < c v) :
    placeVolume (sideLength c) ^ 2 * placeVolume c =
       (Module.finrank ℚ F:ℝ) ^ Module.finrank ℚ F := by
  rw [← volume_pow,← volume_const F,placeVolume,placeVolume,placeVolume,← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  rw [← mul_pow, sideLength, sq_sqrt (div_nonneg (Nat.cast_nonneg _) (hc v).le),
    div_mul_cancel₀ _ (hc _).ne']

private theorem energy_bound (c : InfinitePlace F → ℝ) (hc : ∀ v, 0 < c v) (y : F)
    (hy : exp (-(Module.finrank ℚ F:ℝ)) ≤
      gauss (fun i => placeWeights F c i/2) (embeddingCoords F y)) (v : InfinitePlace F) :
    v y ≤ sideLength c v := by
  rw [gauss, exp_le_exp] at hy
  simp only [energy,div_mul_eq_mul_div,← Finset.sum_div,sum_placeWeights_embeddingCoords_sq]
    at hy
  have hn (w : InfinitePlace F) : 0 ≤ c w * (w y)^2 := mul_nonneg (hc w).le (sq_nonneg _)
  have h₁ := single_le_sum (s := univ) (f := fun w : InfinitePlace F => c w * (w y)^2)
    (fun w _ => hn w) (mem_univ v)
  have h₂ := mul_le_mul_of_nonneg_right (show 2 ≤ π by linarith [Real.pi_gt_three])
    (sum_nonneg (s := univ) (fun w _ => hn w))
  rw [sideLength, Real.le_sqrt (apply_nonneg v _) (div_nonneg (Nat.cast_nonneg _) (hc v).le),
    le_div_iff₀ (hc v)]
  linarith only [hy,h₁,h₂]

structure Bounds (F : Type) [Field F] [NumberField F] : Prop where
  degree : 10000000 ≤ (Module.finrank ℚ F:ℝ)
  disc : ((discr F).natAbs:ℝ) ≤ 96 ^ Module.finrank ℚ F
  height : HeightGap F

theorem seed_box (H : Bounds F) (C : ClassGroup (𝓞 F)) {t : ℝ}
    (ht : 0 < t) (hlt : t ≤ 1/4) (u : logSpace F) :
    placeVolume (sideLength (heckeWeights F (scale F C * (shrink F*t)) u)) ≤
      (65536 * width (Module.finrank ℚ F) t) ^ Module.finrank ℚ F *
        (Ideal.absNorm (rep F C).val:ℝ) := by
  have hp := mul_pos (scale_pos F C) (mul_pos (shrink_pos F) ht)
  have he := volume_identity _ (heckeWeights_pos F hp u)
  have hv : placeVolume (heckeWeights F (scale F C * (shrink F*t)) u) =
      scale F C * (shrink F*t) := prod_heckeWeights_pow_mult F hp u
  rw [hv] at he
  nth_rw 2 [scale_eq] at he
  exact volume_numeric H.degree ht hlt
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors (rep F C)))
    (natAbs_discr_pos F) H.disc (G := 4 ^ nrComplexPlaces F)
    (one_le_pow₀ (by norm_num)) he

variable {S I : Type} [Fintype S]
    {P : S → Place F} {e : I → S → ℕ}

theorem retained (H : Bounds F) (C : ClassGroup (𝓞 F)) (A : Seeds P (rep F C) e)
    (w : RealPlace F) {t : ℝ} (ht : 0 < t) (hlt : t ≤ 1/4) (u : logSpace F) :
    Truncated (A.vec w) (placeWeights F (heckeWeights F (scale F C * (shrink F*t)) u))
      (Sum.inl w) (Module.finrank ℚ F) t := by
  intro p h
  simp only [Seeds.vec_apply, value]
  have hw := width_ge H.degree ht hlt
  have hc := heckeWeights_pos F (mul_pos (scale_pos F C) (mul_pos (shrink_pos F) ht)) u
  exact both_of_box (embedding_of_isReal w.2) H.height
    (mem_nonZeroDivisors_iff_ne_zero.mp (rep F C).property)
    (fun j => A.point_mem w (p j)) (fun j => A.point_pos w (p j))
    (fun j => energy_bound _ hc (A.point w (p j) : F) (h j))
    (by linarith) (seed_box H C ht hlt u) (cutoff_ge _ ht)

end PositiveUnits.Independent
