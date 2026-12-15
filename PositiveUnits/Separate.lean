module

public import PositiveUnits.Group
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Removing all coincidences at a bounded cost in rank

For each equal-value class S in a tuple, multiply its i-th entry by
1 + t Σ(j ∈ S) (i-j). The factors sum to |S| and are pairwise distinct
when t is positive. One sufficiently small t works for the entire finite
family. The list of possible multipliers depends only on the arity and t.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Finset Filter Topology Submodule
open scoped Classical
namespace PositiveUnits.Separate

variable {k : ℕ}

def block (x : Fin k → ℝ) (i : Fin k) := univ.filter fun j => x i = x j

def slope (i : Fin k) (s : Finset (Fin k)) : ℝ :=
  ∑ j ∈ s, ((i.val : ℝ) - j.val)

def multiplier (t : ℝ) (i : Fin k) (s : Finset (Fin k)) : ℝ := 1 + t * slope i s

def split (t : ℝ) (x : Fin k → ℝ) (i : Fin k) := x i * multiplier t i (block x i)

theorem split_sum (t : ℝ) (x : Fin k → ℝ) : ∑ i, split t x i = ∑ i, x i := by
  let f := fun i j : Fin k => if x i = x j then x i * (i.val - (j.val : ℝ)) else 0
  have hf (i j) : f i j = -f j i := by
    by_cases h : x i = x j
    · simp only [f, h, ite_true]
      ring
    · simp [f, h, Ne.symm h]
  have h0 : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => hf j i
  have hh : (∑ i, x i * slope i (block x i)) = 0 := by
    have he : (∑ i, x i * slope i (block x i)) = ∑ i, ∑ j, f i j := by
      simp only [slope, block, mul_sum, sum_filter, f, mul_ite_zero]
    linarith
  calc
    _ = ∑ i, (x i + t * (x i * slope i (block x i))) :=
        sum_congr rfl fun i _ => by unfold split multiplier; ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hh, mul_zero, add_zero]

private theorem slope_ne {x : Fin k → ℝ} {i j : Fin k} (he : x i = x j) (hij : i ≠ j) :
    slope i (block x i) ≠ slope j (block x j) := by
  have h : block x j = block x i := by simp only [block, he]
  rw [h]
  have hc : 0 < ((block x i).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨i, by simp [block]⟩)
  intro heq
  have hd : slope i (block x i) - slope j (block x i) =
      ((block x i).card : ℝ) * (i.val - (j.val : ℝ)) := by
    simp only [slope, ← sum_sub_distrib, sub_sub_sub_cancel_right, sum_const, nsmul_eq_mul]
  rw [heq, sub_self, eq_comm, mul_eq_zero] at hd
  exact hij (Fin.ext (by exact_mod_cast (sub_eq_zero.mp (hd.resolve_left hc.ne'))))

/-- No two originally different entries become equal, including across tuples. -/
def Recovers (T : Finset (Fin k → ℝ)) (t : ℝ) : Prop :=
  ∀ x y : T, ∀ i j, split t x.val i = split t y.val j → x.val i = y.val j

theorem choose_t (K : Subfield ℝ) (T : Finset (Fin k → ℝ)) :
    ∃ t : ℝ, t ∈ K ∧ 0 < t ∧ Recovers T t ∧
      ∀ (i : Fin k) (s : Finset (Fin k)), 0 < multiplier t i s := by
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), Recovers T t := by
    unfold Recovers
    refine eventually_all.mpr fun x => eventually_all.mpr fun y =>
      eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hx : x.val i = y.val j
    · exact .of_forall fun _ _ => hx
    have cont (z : T) (l : Fin k) : ContinuousAt (fun r => split r z.val l) 0 := by
      unfold split multiplier
      fun_prop
    have h := ((cont x i).ne_iff_eventually_ne (cont y j)).mp
      (by simpa [split, multiplier] using hx)
    exact h.mono fun t ht hxy => (ht hxy).elim
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), ∀ (i : Fin k) (s : Finset (Fin k)), 0 < multiplier t i s := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun s => ?_
    have hc : ContinuousAt (fun r => multiplier r i s) 0 := by unfold multiplier; fun_prop
    exact hc (lt_mem_nhds (by simp [multiplier] : 0 < multiplier 0 i s))
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (h1.and h2)).exists
  exact ⟨1/((n:ℝ)+1), K.div_mem K.one_mem (K.add_mem (natCast_mem K n) K.one_mem),
    by positivity, hn⟩

theorem multiplier_mem {K : Subfield ℝ} {t : ℝ} (ht : t ∈ K)
    (i : Fin k) (s : Finset (Fin k)) : multiplier t i s ∈ K :=
  K.add_mem K.one_mem (K.mul_mem ht (K.sum_mem fun _ _ =>
    K.sub_mem (natCast_mem K _) (natCast_mem K _)))

theorem split_inj {T : Finset (Fin k → ℝ)} {t : ℝ} (ht : 0 < t) (h : Recovers T t)
    (x : T) (hp : ∀ i, 0 < x.val i) : Function.Injective (split t x.val) := by
  intro i j hij
  have he := h x x i j hij
  by_contra hn
  have hs := slope_ne he hn
  unfold split multiplier at hij
  rw [← he] at hij
  exact hs (mul_left_cancel₀ ht.ne' (add_left_cancel (mul_left_cancel₀ (hp i).ne' hij)))

def entries (t : ℝ) (x : Fin k → ℝ) := univ.image (split t x)

theorem count {T : Finset (Fin k → ℝ)} {t : ℝ} (h : Recovers T t) :
    T.card ≤ (T.image (entries t)).card * k^k := by
  rw [card_eq_sum_card_image (entries t) T, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨x,_,hxs⟩ := mem_image.mp hs
  have hc : s.card ≤ k := by
    rw [← hxs]
    exact card_image_le.trans (by simp)
  let U := T.filter fun y => entries t y = s
  let f : U → Fin k → s := fun y i => ⟨split t y.val i, by
    rw [← (mem_filter.mp y.property).2]
    exact mem_image_of_mem _ (mem_univ _)⟩
  have hf : Function.Injective f := by
    intro y z he
    refine Subtype.ext (funext fun i => ?_)
    exact h ⟨y.val,(mem_filter.mp y.property).1⟩ ⟨z.val,(mem_filter.mp z.property).1⟩
      i i (congrArg Subtype.val (congrFun he i))
  have hl := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hl
  exact hl.trans (Nat.pow_le_pow_left hc _)

end PositiveUnits.Separate
