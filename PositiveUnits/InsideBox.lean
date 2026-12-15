module

public import PositiveUnits.HeightGap
public import PositiveUnits.FieldBasis
public import PositiveUnits.Discard

/-!
# Two separation estimates in an archimedean box

The linear estimate uses the norm of a nonzero element of the ideal.
The logarithmic estimate uses an absolute height gap and the projective
height of each input divided by the sum. In both estimates the norm
of the ideal cancels.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
open NumberField NumberField.InfinitePlace Height Finset Real
open scoped Classical

namespace PositiveUnits.Independent

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem exp_combination (φ : F →+* ℝ) (y : Fin 8 → F) (hy : ∀ i, 0 < φ (y i))
    (c : Coeff) : exp (∑ i, c i • log (φ (y i))) = φ (∏ i, y i ^ c i) := by
  rw [exp_sum,map_prod]
  exact prod_congr rfl fun i _ => by
    rw [zsmul_eq_mul,exp_int_mul,exp_log (hy _),map_zpow₀]

theorem separated_logs (hl : HeightGap F) (φ : F →+* ℝ) (y : Fin 8 → F)
    (hy : ∀ i, 0 < φ (y i)) {D : ℕ}
    (hu : ∀ i, logHeight₁ (y i) ≤ D * ((Module.finrank ℚ F:ℝ) / 5000)) :
    Separated (fun i => log (φ (y i))) D := by
  intro w hw m c hm he
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hw
  let x := ∏ i, y i ^ v i
  have hx : exp w = φ x := by
    rw [← hv]
    exact exp_combination φ y hy v
  by_contra hn
  have ha := hl φ x (by rw [← hx]; exact exp_pos _)
    (by rw [← hx, ← exp_zero]; exact exp_injective.ne hn)
  have hpow : x^m = ∏ i, y i ^ c i := by
    apply φ.injective
    rw [map_pow, ← hx, ← exp_nat_mul, ← exp_combination φ y hy c]
    rw [zsmul_eq_mul, Int.cast_natCast] at he
    exact congrArg _ he
  have hd : 0 < (Module.finrank ℚ F:ℝ)/5000 := div_pos (Nat.cast_pos.mpr Module.finrank_pos)
    (by norm_num)
  have hc : ((∑ i, (c i).natAbs : ℕ):ℝ) * D < m := by
    rw [mul_comm]
    exact_mod_cast hm
  apply (not_lt_of_ge (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m)))
  rw [← logHeight₁_pow, hpow]
  refine (logHeight₁_prod_le univ _).trans_lt ?_
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hc hd)
  rw [Nat.cast_sum, sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [logHeight₁_zpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu i) (by positivity)

private theorem coordinate_bound (v : InfinitePlace F) {a : Fin 8 → 𝓞 F}
    {M : ℝ} (ha : ∀ i, v (a i : F) ≤ M) (c : Coeff) :
    v (∑ i, c i • (a i : F)) ≤ (↑(∑ i, (c i).natAbs) : ℝ) * M := by
  rw [← norm_embedding_eq, map_sum, Nat.cast_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_embedding_eq]
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (ha _) (abs_nonneg _)

variable {D : ℕ} {H : ℝ} {I : Ideal (𝓞 F)} {M : InfinitePlace F → ℝ}
    {a : Fin 8 → 𝓞 F}

private theorem separated_add (φ : F →+* ℝ) (hI : I ≠ 0)
    (ha : ∀ i, a i ∈ I) (hu : ∀ i (v : InfinitePlace F), v (a i : F) ≤ M v)
    (hH : 0 < H) (hvol : placeVolume M ≤ H ^ Module.finrank ℚ F * (Ideal.absNorm I : ℝ))
    (hD : H ≤ D) :
    Separated (fun i => φ (a i : F)) D := by
  intro w hw m c hm he
  obtain ⟨u,hu'⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hw
  let b := ∑ i, u i • a i
  have hb : b ∈ I := I.sum_mem fun i _ => I.toAddSubgroup.zsmul_mem (ha i) _
  have hφ : φ (b:F) = w := by
    change φ (algebraMap (𝓞 F) F (∑ i, u i • a i)) = w
    simp only [map_sum,map_zsmul]
    exact hu'
  by_contra hn
  have hb' : b ≠ 0 := by
    intro e
    rw [← hφ,e] at hn
    simp at hn
  have he' : (m:ℤ) • (b:F) = ∑ i, c i • (a i : F) := by
    apply φ.injective
    simp only [map_sum,map_zsmul,hφ]
    exact he
  let s : ℝ := (∑ i, (c i).natAbs : ℕ)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hM (v : InfinitePlace F) : (m:ℝ)*v (b:F) ≤ s*M v := by
    have h := coordinate_bound v (fun i => hu i v) c
    rw [← he', ← norm_embedding_eq, map_zsmul,zsmul_eq_mul,norm_mul,Int.cast_natCast,
      Complex.norm_natCast,norm_embedding_eq] at h
    exact h
  have hni : 0 < (Ideal.absNorm I : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))
  have hsmall : s*H < (m:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hD hs).trans_lt ?_
    rw [mul_comm]
    unfold s
    exact_mod_cast hm
  have hlt := mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ hsmall (mul_nonneg hs hH.le) (Module.finrank_pos (R := ℚ) (M := F)).ne')
    hni
  apply not_le.mpr hlt
  calc
    _ ≤ (m:ℝ)^Module.finrank ℚ F * placeVolume (fun v : InfinitePlace F => v (b:F)) :=
      mul_le_mul_of_nonneg_left (ideal_le_volume hb hb') (by positivity)
    _ ≤ s^Module.finrank ℚ F * placeVolume M := by
      rw [← volume_scale, ← volume_scale]
      exact volume_mono (fun v => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg v _)) hM
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left hvol (by positivity)

theorem both_of_box (φ : F →+* ℝ) (hl : HeightGap F) (hI : I ≠ 0)
    (ha : ∀ i, a i ∈ I) (hp : ∀ i, 0 < φ (a i : F))
    (hu : ∀ i (v : InfinitePlace F), v (a i : F) ≤ M v)
    (hH : 0 < H) (hvol : placeVolume M ≤ H ^ Module.finrank ℚ F * (Ideal.absNorm I : ℝ))
    (hD : 40000 * H ≤ D) :
    Both (fun i => φ (a i : F)) D := by
  refine ⟨separated_add φ hI ha hu hH hvol (by linarith),?_⟩
  let b := ∑ i, a i
  have he : (b:F) = ∑ i, (a i : F) := map_sum (algebraMap (𝓞 F) F) a _
  have he' : φ (b:F) = ∑ i, φ (a i : F) := by rw [he,map_sum]
  have hb : b ∈ I := I.sum_mem fun i _ => ha _
  have hp' : 0 < φ (b:F) := he'.symm ▸ sum_pos (fun _ _ => hp _) univ_nonempty
  have hn : b ≠ 0 := by intro e; simp [e] at hp'
  let y := fun i => (a i:F)/(b:F)
  have hφ (i : Fin 8) : normed (fun j => φ (a j : F)) i = φ (y i) := by
    unfold normed y
    rw [map_div₀,he']
  simp only [hφ]
  apply separated_logs hl φ y (fun i => by unfold y; rw [map_div₀]; exact div_pos (hp i) hp')
  intro i
  have hm (v : InfinitePlace F) : v (b:F) ≤ 8*M v := by
    have h := coordinate_bound v (fun j => hu j v) (fun _ => 1)
    simpa [he] using h
  have hni : 0 < (Ideal.absNorm I : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))
  have hh : mulHeight₁ (y i) ≤ (8*H)^Module.finrank ℚ F := by
    apply le_of_mul_le_mul_right _ hni
    refine (pair_height_le (ha i) hb hn (fun v => ?_) hm).trans ?_
    · linarith only [hu i v,apply_nonneg v (a i:F)]
    · rw [volume_scale, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hvol (by positivity)
  have ht := log_le_log (mulHeight₁_pos _) hh
  rw [log_pow] at ht
  refine ht.trans ?_
  have hj := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 8*H)
  have hd := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ F)
  linarith only [mul_le_mul_of_nonneg_left (show log (8*H) ≤ D / (5000:ℝ)
    by linarith only [hj,hD]) hd]

end PositiveUnits.Independent
