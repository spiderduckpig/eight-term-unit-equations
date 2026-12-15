module

public import PositiveUnits.DyadicExtend
public import PositiveUnits.DyadicRate

/-!
# Cover the whole factor of two between consecutive degrees

There are two choices of number of prime ideals. The smaller choice
lowers the first admissible rank, and the larger one covers the rest
of the range. All the inequalities include rounding to whole ideals.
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

namespace PositiveUnits.Dyadic

open Moment
open Physical (Prices budget boost correction_shift)

open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics

open Independent

variable {F : Type} [Field F] [NumberField F]

theorem slots_le (p : Profile F) {k r : ℕ} (h : 0.50000001 * deg F + k ≤ r) :
    rank F + k + 1 ≤ r := by
  have hn : rank F + 1 = nrRealPlaces F + nrComplexPlaces F := by
    unfold rank
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    have := p.realPlace
    omega
  have hl : (nrRealPlaces F : ℝ) + nrComplexPlaces F + k ≤ r := by
    linarith only [deg_eq F,p.complex,h]
  rw [add_right_comm,hn]
  exact_mod_cast hl

theorem base_log : log ((1282:ℝ)/1000) ≤ 0.24843 := by
  have h := log_le_of_logHi_le (y:=1282/1000) (hi:=24843/100000)
    (by norm_num) (by decide +kernel)
  push_cast at h
  linarith

theorem choose_count (p : Profile F) {σ l a b : ℝ} (u : Input σ) (hd : 10000000 ≤ deg F)
    (hz : Budget F (2*(σ+7/16))) (ha : 0.30799 ≤ a) (hb : a + 0.00001 ≤ 11/32)
    (hl : 0.0331 ≤ l) (hr : l ≤ rate a) (hc : 0.24843*b ≤ 8*l)
    (r : ℕ) (hlo : (0.50001001 + a) * deg F ≤ r) (hhi : (r:ℝ) ≤ b * deg F) :
    ManyFull r (((1282:ℝ)/1000)^r) := by
  let x := (a + 0.00001) * deg F
  have hx : 0 ≤ x := mul_nonneg (by linarith) (deg_pos F).le
  let k := ⌊x⌋₊
  have hk : a * deg F ≤ k := by
    unfold k
    have h := Nat.lt_floor_add_one x
    unfold x at h ⊢
    linarith only [hd,h]
  have hu : (k:ℝ) ≤ 11/32 * deg F :=
    (Nat.floor_le hx).trans (mul_le_mul_of_nonneg_right hb (deg_pos F).le)
  have hs : 0.50000001 * deg F + k ≤ r := by
    have h : (k:ℝ) ≤ (a + 0.00001) * deg F := Nat.floor_le hx
    linarith only [h,hlo]
  refine ManyWith.mono (extend (count p u hd hz ha hl hr k hk hu) (slots_le p hs)) ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow,log_exp]
  push_cast
  linarith only [hhi,mul_le_mul_of_nonneg_left base_log (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_right hc (deg_pos F).le]

theorem interval (p : Profile F) {σ : ℝ} (u : Input σ) (hd : 10000000 ≤ deg F)
    (hz : Budget F (2*(σ+7/16))) (r : ℕ)
    (hlo : 0.80801 * deg F ≤ r) (hhi : (r:ℝ) ≤ 1.61602 * deg F) :
    ManyFull r (((1282:ℝ)/1000)^r) := by
  by_cases h : (r:ℝ) ≤ 0.84376 * deg F
  · apply choose_count p (a:=0.30799) (l:=0.0331) (b:=0.84376) u hd hz
    · norm_num
    · norm_num
    · norm_num
    · norm_num [rate,PositiveUnits.price,baseDensity,base]
    · norm_num
    · linarith only [hlo,hd]
    · exact h
  · apply choose_count p (a:=0.34374) (l:=0.0502) (b:=1.61602) u hd hz
    · norm_num
    · norm_num
    · norm_num
    · norm_num [rate,PositiveUnits.price,baseDensity,base]
    · norm_num
    · linarith only [h,hd]
    · exact hhi

end PositiveUnits.Dyadic
