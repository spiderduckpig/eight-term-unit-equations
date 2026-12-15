module

public import PositiveUnits.UniformLocal
public import PositiveUnits.PhysicalFactor

/-!
# Ratios of the four local Mellin integrals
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

open Physical (Blend)
open Cert

def along (s : ℕ) (x : ℕ) : ℝ := (s:ℝ)*x / (128*(s+2*(x:ℝ)))
def across (x y : ℕ) : ℝ := (x:ℝ)*y / (128*(x+(y:ℝ)))
def inner (s : ℕ) (σ : ℝ) :=
  ∑ i : Fin 3, H.p false i * along s (Cert.width i) ^ (2*σ)
def avg (f : ℕ → ℝ) :=
  (∑ u : Digit 15, localWeight false u * f (sp u)) / localMass 15 false

theorem along_pos (s : ℕ) (hs : 0 < s) (i : Fin 3) :
    0 < along s (Cert.width i) := by
  have := width_pos i
  unfold along
  positivity

theorem inner_pos (s : ℕ) (hs : 0 < s) (σ : ℝ) : 0 < inner s σ :=
  sum_pos (fun i _ => mul_pos (H.hp _ _) (Real.rpow_pos_of_pos (along_pos s hs i) _))
    univ_nonempty

theorem K_base (u : Digit 15) : K.base false u = (sp u:ℝ)/256 := by
  simp only [Blend.base,K,rate,Bool.false_eq_true,ite_false]
  have := sp_pos u
  field_simp
  ring

theorem H_base (i : Fin 3) : H.base false i = (Cert.width i:ℝ)/128 := by
  simp only [Blend.base,H,Bool.false_eq_true,ite_false]
  have := width_pos i
  field_simp

theorem HK_base (i : Fin 3) (u : Digit 15) :
    HK.base false (i,u) = along (sp u) (Cert.width i) := by
  simp only [Blend.base,HK,Blend.times,K,H,rate,Bool.false_eq_true,ite_false,along]
  have := sp_pos u
  have hi := width_pos i
  field_simp

theorem HH_base (i j : Fin 3) :
    HH.base false (i,j) = across (Cert.width i) (Cert.width j) := by
  simp only [Blend.base,HH,Blend.times,H,Bool.false_eq_true,ite_false,across]
  have := width_pos i
  have hj := width_pos j
  field_simp
  ring

theorem ratio_K (σ : ℝ) :
    K.ratio false σ = avg (fun s => ((s:ℝ)/256)^(2*σ)) := by
  simp only [Blend.ratio,avg,Bool.false_eq_true,ite_false,K_base,Finset.sum_div]
  refine sum_congr rfl fun u _ => ?_
  change prob false u * _ = _
  rw [prob,div_mul_eq_mul_div]

theorem ratio_HK (σ : ℝ) :
    HK.ratio false σ = avg (fun s => inner s σ) := by
  simp only [Blend.ratio,avg,Fintype.sum_prod_type,Bool.false_eq_true,ite_false,
    HK_base,Finset.sum_div,inner,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
  change (H.p false i * prob false u) * _ = _
  rw [prob]
  ring

theorem input_sum (f : ℕ → ℕ) (d : ℝ) :
    (input f : ℝ)/((den:ℝ)*d) =
      ∑ i : Fin 3, H.p false i * ((f (Cert.width i):ℝ)/d) := by
  rw [input,cast_total,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul,← div_mul_div_comm]
  rfl

theorem upper_avg (f : ℕ → ℝ) (g : ℕ → ℕ) (d : ℝ) (hd : 0 < d)
    (hf : ∀ s, 0 < s → 0 ≤ f s)
    (hg : ∀ s, 0 < s → f s ≤ (g s : ℝ)/d) :
    avg f ≤ (grid 15 (fun s w => (w+1)*g s):ℝ)/((Cert.low:ℝ)*d) := by
  have hl : 0 < (Cert.low:ℝ) := by rw [low_eq]; norm_num
  have hp := prec_pos
  have hn : 0 ≤ ∑ u : Digit 15, localWeight false u * f (sp u) :=
    sum_nonneg fun u _ => mul_nonneg (localWeight_pos _ _).le (hf _ (sp_pos u))
  refine (div_le_div_of_nonneg_left hn (by positivity) low_bound).trans ?_
  rw [grid_sum,div_le_div_iff₀ (by positivity) (by positivity),sum_mul,sum_mul]
  refine sum_le_sum fun u _ => ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mass_bounds u).2 (hg _ (sp_pos u)) (hf _ (sp_pos u)) (by positivity))
    (by positivity)).trans_eq ?_
  push_cast
  field_simp

theorem lower_avg (f : ℕ → ℝ) (g : ℕ → ℕ) (d : ℝ) (hd : 0 < d)
    (hf : ∀ s, 0 < s → 0 ≤ f s)
    (hg : ∀ s, 0 < s → (g s : ℝ)/d ≤ f s) :
    (grid 15 (fun s w => w*g s):ℝ)/((high 15:ℝ)*d) ≤ avg f := by
  have hh : 0 < (high 15:ℝ) := by rw [high_eq]; norm_num
  have hp := prec_pos
  have hn : 0 ≤ ∑ u : Digit 15, localWeight false u * f (sp u) :=
    sum_nonneg fun u _ => mul_nonneg (localWeight_pos _ _).le (hf _ (sp_pos u))
  refine le_trans ?_ (div_le_div_of_nonneg_left hn (localMass_pos _ _) (high_bound 15))
  rw [grid_sum,div_le_div_iff₀ (by positivity) (by positivity),sum_mul,sum_mul]
  refine sum_le_sum fun u _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul (mass_bounds u).1
    (hg _ (sp_pos u)) (by positivity) (localWeight_pos _ _).le) (by positivity))
  push_cast
  exact le_of_eq (by field_simp)

end PositiveUnits.Uniform
