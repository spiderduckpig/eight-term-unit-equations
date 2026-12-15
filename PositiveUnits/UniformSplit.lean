module

public import PositiveUnits.UniformBilling
public import PositiveUnits.UniformUpper

/-!
# Pay for the overlap of two adjacent fields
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

open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics
open Independent

variable {F : Type} [Field F] [NumberField F]

variable {σ : ℝ}

private theorem upgrade {k r : ℕ}
    (h : ManyFull k (exp (0.033755 * (r:ℝ) / deg F * deg F)^8)) (hk : k ≤ r) :
    ManyFull r (((131001:ℝ)/100000)^r) := by
  refine ManyWith.mono (Dyadic.extend h hk) ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow,log_exp,div_mul_cancel₀ _ (deg_pos F).ne']
  push_cast
  linarith only [mul_le_mul_of_nonneg_left base_log (Nat.cast_nonneg (α:=ℝ) r)]

/-- On the smaller field, keep as many places as possible up to 0.56 d. -/
theorem high (p : Profile F) (v : Input σ) (hd : 1000000000 ≤ deg F)
    (hz : Budget F (2*(σ+7/16))) {b : ℝ} (hb : baseDensity ≤ b)
    (hbd : b ≤ density F) (hb' : b ≤ 0.365) (r : ℕ)
    (hlo : 1.08 * deg F ≤ r)
    (hhi : 0.033755*r ≤ (0.053205 + (b-baseDensity)*0.1) * deg F) :
    ManyFull r (((131001:ℝ)/100000)^r) := by
  let n := ⌊0.56 * deg F⌋₊
  have hn : 0.55999 * deg F ≤ n := by
    have := Nat.lt_floor_add_one (0.56*deg F)
    unfold n
    linarith only [hd,this]
  have hn' : (n:ℝ) ≤ 0.56 * deg F := Nat.floor_le (mul_nonneg (by norm_num) (deg_pos F).le)
  let k := min n (Fintype.card (pool F))
  obtain ⟨u,he,hu⟩ := pick F k (min_le_right _ _)
  have hk : 0.287 * deg F ≤ u.card := by
    rw [he]
    unfold k
    rw [Nat.cast_min]
    refine le_min (by linarith only [hd,hn]) ?_
    rw [← density_mul]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num [baseDensity] : (0.287:ℝ) ≤ baseDensity).trans (hb.trans hbd)) (deg_pos F).le
  have hc : u.card = Fintype.card (pool F) ∨ (b + 0.3811/2) * deg F ≤ u.card := by
    rcases le_total (Fintype.card (pool F)) n with h|h
    · exact Or.inl (he.trans (min_eq_right h))
    · right
      rw [he,show k = n from min_eq_left h]
      linarith only [hn,hd,mul_le_mul_of_nonneg_right hb' (deg_pos F).le]
  have hs : 0.50000001 * deg F + u.card ≤ r := by
    have h : (u.card:ℝ) ≤ (n:ℝ) := by exact_mod_cast (he.le.trans (min_le_left _ _))
    linarith only [hlo,hd,h,hn']
  refine upgrade (F:=F) (broad p v hd hz hu hk hb hbd hc ?_ ?_) (Dyadic.slots_le p hs)
  · exact (le_div_iff₀ (deg_pos F)).mpr (by linarith only [hlo,hd])
  · exact (div_le_iff₀ (deg_pos F)).mpr hhi

/-- When extra places are sparse, the larger field can afford to
discard all the places that would exceed the prescribed rank. -/
theorem low (p : Profile F) (v : Input σ) (hd : 1000000000 ≤ deg F)
    (hz : Budget F (2*(σ+7/16))) (hbd : density F ≤ 0.365) (r : ℕ)
    (hlo : 0.78795 * deg F ≤ r) (hhi : (r:ℝ) ≤ 0.80801 * deg F) :
    ManyFull r (((131001:ℝ)/100000)^r) := by
  let x := (r:ℝ) - 0.50000001 * deg F
  have hx : 0 ≤ x := by unfold x; linarith only [hlo,hd]
  let k := ⌊x⌋₊
  have hk : (r:ℝ) - 0.500001 * deg F ≤ (k:ℝ) := by
    have h := Nat.lt_floor_add_one x
    unfold x at h
    unfold k x
    linarith only [hd,h]
  have hk' : (k:ℝ) ≤ (r:ℝ) - 0.50000001 * deg F := Nat.floor_le hx
  have hm : (k:ℝ) ≤ baseDensity * deg F := by
    unfold baseDensity
    linarith only [hhi,hd,hk']
  have hc : (k:ℝ) ≤ (Fintype.card (pool F):ℝ) := by
    rw [← density_mul]
    exact hm.trans (mul_le_mul_of_nonneg_right (density_lb F p) (deg_pos F).le)
  obtain ⟨u,he,hu⟩ := pick F k (Nat.cast_le.mp hc)
  let a := (k:ℝ) / deg F
  have ea : a * deg F = (k:ℝ) := div_mul_cancel₀ _ (deg_pos F).ne'
  have ha : 0.287 ≤ a := (le_div_iff₀ (deg_pos F)).mpr (by linarith only [hk,hlo,hd])
  have ha' : a ≤ baseDensity := (div_le_iff₀ (deg_pos F)).mpr hm
  have hs : 0.50000001 * deg F + u.card ≤ r := by rw [he]; linarith only [hk']
  refine upgrade (F:=F) (narrow p v hd hz hu (a:=a) (by rw [he,ea]) hbd ha ha' ?_ ?_)
    (Dyadic.slots_le p hs)
  · exact (le_div_iff₀ (deg_pos F)).mpr (by linarith only [hlo,hd])
  · apply (div_le_iff₀ (deg_pos F)).mpr
    unfold lossRate baseDensity
    linarith only [ea,hk,hd,hlo]

end PositiveUnits.Uniform
