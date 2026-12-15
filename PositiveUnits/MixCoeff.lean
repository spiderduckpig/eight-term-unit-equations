module

public import PositiveUnits.MixLocal

/-!
# Exact Mellin coefficients for the two local frequencies

Bracket the sixteenth-moment comparison near σ = 1/16 and the
shifted comparison near 17/256. Only integer powers are needed
for the two tables. All entries have denominator one million.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Real Filter Topology Finset
open scoped Classical

namespace PositiveUnits.Mix

def lowNum : Fin 16 → ℕ :=
  ![825683,951805,992865,1014638,1028323,1037770,1044700,1050008,
    1054207,1057613,1060432,1062805,1064829,1066577,1068102,1069444]

def highNum : Fin 16 → ℕ :=
  ![815859,948872,992422,1015561,1030120,1040178,1047560,1053216,
    1057692,1061323,1064329,1066860,1069019,1070884,1072510,1073942]

def low (j : Digit 15) := (lowNum j : ℝ) / 1000000
def high (j : Digit 15) := (highNum j : ℝ) / 1000000

set_option maxHeartbeats 10500000 in
theorem low_le (j : Digit 15) : low j ≤ base false j ^ ((2:ℝ)*(1/16)) := by
  apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide)
    (Real.rpow_pos_of_pos (base_pos _ _) _).le
  rw [← Real.rpow_mul_natCast (base_pos _ _).le,
    show (2:ℝ)*(1/16)*(↑(8:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  fin_cases j <;> norm_num [base,coeff,rate,frequency,spacing,low,lowNum]

set_option maxHeartbeats 13000000 in
theorem le_high (j : Digit 15) :
    base false j ^ ((2:ℝ)*(1/16+1/256)) ≤ high j := by
  apply le_of_pow_le_pow_left₀ (show (128:ℕ) ≠ 0 by decide) (by unfold high; positivity)
  rw [← Real.rpow_mul_natCast (base_pos _ _).le,
    show (2:ℝ)*(1/16+1/256)*(↑(128:ℕ):ℝ) = (↑(17:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  fin_cases j <;> norm_num [base,coeff,rate,frequency,spacing,high,highNum]

set_option maxHeartbeats 15000000 in
theorem lower :
    localMass 15 false < ∑ j : Digit 15, localWeight false j * low j := by
  norm_num [low,lowNum,localMass,localWeight,amp,rate,frequency,spacing,Digit,
    Fin.sum_univ_succ,Nat.choose]

set_option maxHeartbeats 15000000 in
theorem upper :
    (∑ j : Digit 15, localWeight false j * high j) < 1.0003 * localMass 15 false := by
  norm_num [high,highNum,localMass,localWeight,amp,rate,frequency,spacing,Digit,
    Fin.sum_univ_succ,Nat.choose]

theorem ratio0 : 1 < ratio false (1/16) := by
  simp only [ratio,Bool.false_eq_true,ite_false,prob,div_mul_eq_mul_div,← Finset.sum_div]
  rw [lt_div_iff₀ (localMass_pos _ _),one_mul]
  exact lower.trans_le (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (low_le i) (localWeight_pos _ _).le)

theorem ratio1 : ratio false (1/16+1/256) < 1.0003 := by
  simp only [ratio,Bool.false_eq_true,ite_false,prob,div_mul_eq_mul_div,← Finset.sum_div]
  rw [div_lt_iff₀ (localMass_pos _ _)]
  exact lt_of_le_of_lt (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (le_high i) (localWeight_pos _ _).le) upper

theorem continuous_ratio : Continuous (ratio false) := by
  unfold ratio
  fun_prop (disch := first | exact (base_pos _ _).ne' | exact (base_pos _ _).le)

theorem near :
    ∀ᶠ σ : ℝ in 𝓝[>] (1/16), 1 < ratio false σ ∧ ratio false (σ+1/256) < 1.0003 := by
  have hh : Continuous (fun σ : ℝ => ratio false (σ+1/256)) :=
    continuous_ratio.comp (continuous_id.add continuous_const)
  apply eventually_nhdsWithin_of_eventually_nhds
  exact (continuous_ratio.continuousAt.eventually (lt_mem_nhds ratio0)).and
    (hh.continuousAt.eventually (gt_mem_nhds ratio1))

end PositiveUnits.Mix
