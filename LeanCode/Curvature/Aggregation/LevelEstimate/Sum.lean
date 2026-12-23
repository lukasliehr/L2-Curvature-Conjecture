import Curvature.Aggregation.LevelEstimate.Weights

/-!
# The bound for the sum of the squares

For Lemma `opt:level`, the end of step 2. Let `|W(v)| ≤ E` in a Hilbert space `H`, let the
increments of the tests `s_j : ℝ → H` satisfy `|s_j(b)-s_j(a)|² ≤ ℓ_j ∫_a^b δ_j` for
`0 ≤ b-a ≤ ℓ_j`, and let `|s_j(v)|² ≤ M(v)` for all `j ≤ n`. The adjacent differences `D_j` of the
averages of the pairings
`⟨W,s_j⟩` satisfy `∑ ‖D_j⟨W,s_j⟩‖₂² ≤ 6E² (∫ M + ∑ ℓ_j² ∫ δ_j)`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace Curvature.Aggregation.LevelEstimate

open ScalarSmoothing (len len_pos len_succ)

theorem enorm_add_sq_le {F : Type*} [NormedAddCommGroup F] (x y : F) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  rw [← ENNReal.ofReal_ofNat 2]
  simp only [square_ofReal]
  rw [← ENNReal.ofReal_mul zero_le_two,← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : ℝ → H} {E : ℝ}

/-- One averaged pairing. The error involves the window `(v,v+ℓ]` with `ℓ = 2h`. -/
theorem jump_sq_le (hW : StronglyMeasurable W) (hE : ∀ v, ‖W v‖ ≤ E) {s : ℝ → H}
    (hs : StronglyMeasurable s) {K : ℝ} (hK : ∀ v, ‖s v‖ ≤ K) {δ : ℝ → ℝ≥0∞}
    (hδ : ∫⁻ v, δ v ≠ ⊤) {h : ℝ} (hh : 0 < h)
    (hd : ∀ a b, a ≤ b → b ≤ a + 2 * h →
      ‖s b - s a‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * h) * ∫⁻ w in Ioc a b, δ w) (v : ℝ) :
    ‖jump h (fun v => ⟪s v,W v⟫_ℂ) v‖ₑ ^ 2 ≤ 2 * (‖s v‖ₑ ^ 2 * ‖jump h W v‖ₑ ^ 2) +
      2 * (ENNReal.ofReal (E ^ 2) *
        (ENNReal.ofReal (2 * h) * ∫⁻ w in Ioc v (v + 2 * h), δ w)) := by
  set Y : ℝ≥0∞ := ENNReal.ofReal (2 * h) * ∫⁻ w in Ioc v (v + 2 * h), δ w
  have hY : Y ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top hδ (setLIntegral_le_lintegral _ _))
  have hX (r : ℝ) (hr : r ∈ Icc 0 (2 * h)) : ‖s (v + r) - s v‖ ≤ √Y.toReal := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal hY,← square_ofReal]
    refine (hd v (v + r) (by linarith [hr.1]) (by linarith [hr.2])).trans ?_
    exact mul_le_mul_right (lintegral_mono_set (Ioc_subset_Ioc_right (by linarith [hr.2]))) _
  have h₁ := jump_pairing hW hE hs hK hh v hX
  have h₂ : ‖jump h (fun v => ⟪s v,W v⟫_ℂ) v - ⟪s v,jump h W v⟫_ℂ‖ₑ ^ 2 ≤
      ENNReal.ofReal (E ^ 2) * Y := by
    have h₃ : ENNReal.ofReal (E ^ 2) * Y = ENNReal.ofReal ((√Y.toReal * E) ^ 2) := by
      rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,mul_comm,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hY]
    rw [h₃,square_ofReal]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
  have h₃ : ‖⟪s v,jump h W v⟫_ℂ‖ₑ ^ 2 ≤ ‖s v‖ₑ ^ 2 * ‖jump h W v‖ₑ ^ 2 := by
    simp only [square_ofReal]
    rw [← ENNReal.ofReal_mul (by positivity),← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2)
  have h₄ := enorm_add_sq_le ⟪s v,jump h W v⟫_ℂ
    (jump h (fun v => ⟪s v,W v⟫_ℂ) v - ⟪s v,jump h W v⟫_ℂ)
  rw [add_sub_cancel] at h₄
  exact h₄.trans (add_le_add (mul_le_mul_right h₃ _) (mul_le_mul_right h₂ _))

variable {n : ℕ} {s : ℕ → ℝ → H} {δ : ℕ → ℝ → ℝ≥0∞} {M : ℝ → ℝ≥0∞}

/-- The squared tests, with zero after the last index. -/
def squares (n : ℕ) (s : ℕ → ℝ → H) (j : ℕ) (v : ℝ) : ℝ≥0∞ := if j ≤ n then ‖s j v‖ₑ ^ 2 else 0

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem squares_measurable (hs : ∀ j ≤ n, StronglyMeasurable (s j)) (j : ℕ) :
    Measurable (squares n s j) := by
  by_cases hj : j ≤ n
  · have h₁ : squares n s j = fun v => ‖s j v‖ₑ ^ 2 := funext fun v => if_pos hj
    rw [h₁]
    exact (hs j hj).enorm.pow_const 2
  · have h₁ : squares n s j = fun _ => 0 := funext fun v => if_neg hj
    rw [h₁]
    exact measurable_const

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The integral of the last weight. -/
theorem weight_integral (hδ : ∀ j ≤ n, Measurable (δ j))
    (hd : ∀ j ≤ n, ∀ a b, a ≤ b → b ≤ a + len j →
      ‖s j b - s j a‖ₑ ^ 2 ≤ ENNReal.ofReal (len j) * ∫⁻ w in Ioc a b, δ j w)
    (hM : Measurable M) (hsM : ∀ j ≤ n, ∀ v, ‖s j v‖ₑ ^ 2 ≤ M v) :
    ∫⁻ v, weight (squares n s) (n + 1) v ≤ 2 * ((∫⁻ v, M v) +
      ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j ^ 2) * ∫⁻ v, δ j v) := by
  have h₁ (v : ℝ) : weight (squares n s) (n + 1) v ≤ 2 * M v + 2 *
      ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j) * ∫⁻ w in Ioc (v - len j) v, δ j w := by
    refine weight_le _ v fun k hk r hr => ?_
    by_cases hn : k ≤ n
    · have h₂ := enorm_add_sq_le (s k v) (s k (v - r) - s k v)
      rw [add_sub_cancel,← neg_sub (s k v),enorm_neg] at h₂
      rw [squares,if_pos hn]
      refine h₂.trans (add_le_add (mul_le_mul_right (hsM k hn v) _) (mul_le_mul_right ?_ _))
      have hr' : r ≤ len k := hr.2.trans (by linarith [len_pos (n + 1)])
      refine (hd k hn (v - r) v (by linarith [hr.1]) (by linarith)).trans ?_
      refine (mul_le_mul_right (lintegral_mono_set (Ioc_subset_Ioc_left
        (by linarith : v - len k ≤ v - r))) _).trans ?_
      exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (len j) *
        ∫⁻ w in Ioc (v - len j) v, δ j w) (fun _ _ => zero_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    · rw [squares,if_neg hn]
      exact zero_le
  have h₂ (j : ℕ) (hj : j ∈ Finset.range (n + 1)) : Measurable fun v =>
      ENNReal.ofReal (len j) * ∫⁻ w in Ioc (v - len j) v, δ j w := by
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Measurable.const_mul ?_ _
    let A : Set (ℝ × ℝ) := {z | z.2 ∈ Ioc (z.1 - len j) z.1}
    have hA : MeasurableSet A := (measurableSet_lt (measurable_fst.sub_const _)
      measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
    have h₃ := (((hδ j hj').comp measurable_snd).indicator hA).lintegral_prod_right'
      (ν := (volume : Measure ℝ))
    have h₄ : (fun v => ∫⁻ w in Ioc (v - len j) v, δ j w) =
        fun v => ∫⁻ w, A.indicator (δ j ∘ Prod.snd) (v,w) := funext fun v => by
      rw [← lintegral_indicator measurableSet_Ioc]
      rfl
    rw [h₄]
    exact h₃
  refine (lintegral_mono h₁).trans_eq ?_
  rw [lintegral_add_left (hM.const_mul 2),lintegral_const_mul _ hM,
    lintegral_const_mul _ (Finset.measurable_sum _ h₂),lintegral_finsetSum _ h₂,mul_add]
  refine congrArg (fun x => _ + 2 * x) (Finset.sum_congr rfl fun j hj => ?_)
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,window_left (hδ j hj'),← mul_assoc,
    ← ENNReal.ofReal_mul (len_pos j).le,sq]

/-- The sum of the squares of the averaged pairings. -/
theorem sum_jump_sq (hW : StronglyMeasurable W) (hE : ∀ v, ‖W v‖ ≤ E)
    (hs : ∀ j ≤ n, StronglyMeasurable (s j)) (hK : ∀ j ≤ n, ∃ K : ℝ, ∀ v, ‖s j v‖ ≤ K)
    (hδ : ∀ j ≤ n, Measurable (δ j)) (hδ' : ∀ j ≤ n, ∫⁻ v, δ j v ≠ ⊤)
    (hd : ∀ j ≤ n, ∀ a b, a ≤ b → b ≤ a + len j →
      ‖s j b - s j a‖ₑ ^ 2 ≤ ENNReal.ofReal (len j) * ∫⁻ w in Ioc a b, δ j w)
    (hM : Measurable M) (hsM : ∀ j ≤ n, ∀ v, ‖s j v‖ₑ ^ 2 ≤ M v) :
    ∑ j ∈ Finset.range (n + 1),
        ∫⁻ v, ‖jump (len (j + 1)) (fun v => ⟪s j v,W v⟫_ℂ) v‖ₑ ^ 2 ≤
      ENNReal.ofReal (6 * E ^ 2) * ((∫⁻ v, M v) +
        ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j ^ 2) * ∫⁻ v, δ j v) := by
  set D : ℝ≥0∞ := ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j ^ 2) * ∫⁻ v, δ j v
  have hl (j : ℕ) : 2 * len (j + 1) = len j := by rw [len_succ]; ring
  have h₁ (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ∫⁻ v, ‖jump (len (j + 1)) (fun v => ⟪s j v,W v⟫_ℂ) v‖ₑ ^ 2 ≤
        2 * (∫⁻ v, weight (squares n s) j v * ‖jump (len (j + 1)) W v‖ₑ ^ 2) +
          2 * (ENNReal.ofReal (E ^ 2) * (ENNReal.ofReal (len j ^ 2) * ∫⁻ v, δ j v)) := by
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨K,hK⟩ := hK j hj'
    have h₂ (v : ℝ) := jump_sq_le hW hE (hs j hj') hK (hδ' j hj') (len_pos (j + 1))
      (by rw [hl]; exact hd j hj') v
    simp only [hl] at h₂
    have hm : Measurable fun v => weight (squares n s) j v * ‖jump (len (j + 1)) W v‖ₑ ^ 2 :=
      (weight_measurable (squares_measurable hs) j).mul
        ((jump_measurable hW (len_pos _).le).enorm.pow_const 2)
    calc _ ≤ ∫⁻ v, 2 * (weight (squares n s) j v * ‖jump (len (j + 1)) W v‖ₑ ^ 2) +
          2 * (ENNReal.ofReal (E ^ 2) *
            (ENNReal.ofReal (len j) * ∫⁻ w in Ioc v (v + len j), δ j w)) := by
          refine lintegral_mono fun v => (h₂ v).trans ?_
          gcongr
          refine le_trans ?_ (le_weight _ j v)
          rw [squares,if_pos hj']
      _ = _ := by
          rw [lintegral_add_left (hm.const_mul 2),lintegral_const_mul _ hm,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,window_right (hδ j hj'),
            ← mul_assoc (ENNReal.ofReal (len j)),← ENNReal.ofReal_mul (len_pos j).le,← sq]
  have h₂ := weight_telescope hW hE (squares_measurable hs) (n + 1)
  have h₃ : ∫⁻ v, weight (squares n s) (n + 1) v * ‖avg (len (n + 1)) W v‖ₑ ^ 2 ≤
      ENNReal.ofReal (E ^ 2) * (2 * ((∫⁻ v, M v) + D)) := by
    refine le_trans ?_ (mul_le_mul_right (weight_integral hδ hd hM hsM) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [mul_comm,square_ofReal]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (avg_norm_le (len_pos _) hE v) 2)) _
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  have h₄ : ENNReal.ofReal (6 * E ^ 2) = 6 * ENNReal.ofReal (E ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  calc _ ≤ 2 * (ENNReal.ofReal (E ^ 2) * (2 * ((∫⁻ v, M v) + D))) +
        2 * (ENNReal.ofReal (E ^ 2) * ((∫⁻ v, M v) + D)) := by
        gcongr
        · exact h₂.trans h₃
        · exact le_add_self
    _ = _ := by rw [h₄]; ring

end Curvature.Aggregation.LevelEstimate
