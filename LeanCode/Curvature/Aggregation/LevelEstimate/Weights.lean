import Curvature.Aggregation.LevelEstimate.Averages

/-!
# The sum of the averaged pairings

For Lemma `opt:level`, step 2. Let `W` be a bounded measurable family in a Hilbert space and let
`s_j` be the tests. The difference of two adjacent averages of `⟨W,s_j⟩` is the pairing of `s_j`
with the difference of the averages of `W`, up to an error which involves only increments of `s_j`.
For the main terms the parallelogram identity is multiplied by the weights
`m_{j+1}(v) = max (|s_{j+1}(v)|², m_j(v), m_j(v-ℓ_{j+1}))`, and the sum over `j` telescopes. The
last weight at `v` is one of the values `|s_k(v-r)|²` with `0 ≤ r ≤ ℓ_k`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace Curvature.Aggregation.LevelEstimate

open ScalarSmoothing (len len_pos len_succ)

section Weight

/-- The weights `m_0 = a_0` and `m_{j+1}(v) = max (a_{j+1}(v), m_j(v), m_j(v-ℓ_{j+1}))`. -/
def weight (a : ℕ → ℝ → ℝ≥0∞) : ℕ → ℝ → ℝ≥0∞
  | 0, v => a 0 v
  | j + 1, v => max (a (j + 1) v) (max (weight a j v) (weight a j (v - len (j + 1))))

variable {a : ℕ → ℝ → ℝ≥0∞}

theorem weight_measurable (ha : ∀ j, Measurable (a j)) (j : ℕ) : Measurable (weight a j) := by
  induction j with
  | zero => exact ha 0
  | succ j hj => exact (ha _).max (hj.max (hj.comp (measurable_id.sub_const _)))

theorem le_weight (a : ℕ → ℝ → ℝ≥0∞) (j : ℕ) (v : ℝ) : a j v ≤ weight a j v := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_left _ _

/-- Every weight is attained by a test with a shift of at most `ℓ_k-ℓ_j`. -/
theorem weight_le {X : ℝ≥0∞} (j : ℕ) (v : ℝ)
    (h : ∀ k ≤ j, ∀ r ∈ Icc (0:ℝ) (len k - len j), a k (v - r) ≤ X) : weight a j v ≤ X := by
  induction j generalizing v with
  | zero =>
    have h₁ := h 0 le_rfl 0 ⟨le_rfl,by rw [sub_self]⟩
    rw [sub_zero] at h₁
    exact h₁
  | succ j hj =>
    have hl := len_succ j
    have hp := len_pos j
    refine max_le ?_ (max_le (hj v fun k hk r hr => ?_) (hj _ fun k hk r hr => ?_))
    · simpa only [sub_zero] using h (j + 1) le_rfl 0 ⟨le_rfl,by rw [sub_self]⟩
    · exact h k (hk.trans j.le_succ) r ⟨hr.1,by linarith [hr.2]⟩
    · have h₁ := h k (hk.trans j.le_succ) (len (j + 1) + r)
        ⟨by linarith [hr.1],by linarith [hr.2]⟩
      rwa [← sub_sub] at h₁

end Weight

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {W : ℝ → H} {E : ℝ}

/-- The parallelogram identities, multiplied by the weights and summed. -/
theorem weight_telescope (hW : StronglyMeasurable W) (hE : ∀ v, ‖W v‖ ≤ E)
    {a : ℕ → ℝ → ℝ≥0∞} (ha : ∀ j, Measurable (a j)) (k : ℕ) :
    ∑ j ∈ Finset.range k, ∫⁻ v, weight a j v * ‖jump (len (j + 1)) W v‖ₑ ^ 2 ≤
      ∫⁻ v, weight a k v * ‖avg (len k) W v‖ₑ ^ 2 := by
  induction k with
  | zero => simp
  | succ k hk =>
    have hp := (len_pos (k + 1)).le
    have hm := weight_measurable ha k
    have hA : Measurable fun v => weight a k v * ‖avg (len k) W v‖ₑ ^ 2 :=
      hm.mul ((avg_measurable hW (len_pos k).le).enorm.pow_const 2)
    have hA' : Measurable fun v => weight a k v * ‖avg (len (k + 1)) W v‖ₑ ^ 2 :=
      hm.mul ((avg_measurable hW hp).enorm.pow_const 2)
    have h₁ (v : ℝ) : ‖avg (len k) W v‖ₑ ^ 2 + ‖jump (len (k + 1)) W v‖ₑ ^ 2 =
        2⁻¹ * (‖avg (len (k + 1)) W v‖ₑ ^ 2 +
          ‖avg (len (k + 1)) W (v + len (k + 1))‖ₑ ^ 2) := by
      have h₂ := jump_parallelogram hW hE (len (k + 1)) v
      rwa [show 2 * len (k + 1) = len k by rw [len_succ]; ring,add_comm] at h₂
    have h₂ : ∫⁻ v, weight a k v * ‖avg (len (k + 1)) W (v + len (k + 1))‖ₑ ^ 2 =
        ∫⁻ v, weight a k (v - len (k + 1)) * ‖avg (len (k + 1)) W v‖ₑ ^ 2 := by
      rw [← lintegral_add_right_eq_self (fun v => weight a k (v - len (k + 1)) *
        ‖avg (len (k + 1)) W v‖ₑ ^ 2) (len (k + 1))]
      simp only [add_sub_cancel_right]
    rw [Finset.sum_range_succ]
    calc _ ≤ (∫⁻ v, weight a k v * ‖avg (len k) W v‖ₑ ^ 2) +
          ∫⁻ v, weight a k v * ‖jump (len (k + 1)) W v‖ₑ ^ 2 := by gcongr
      _ = ∫⁻ v, 2⁻¹ * (weight a k v * ‖avg (len (k + 1)) W v‖ₑ ^ 2 +
          weight a k v * ‖avg (len (k + 1)) W (v + len (k + 1))‖ₑ ^ 2) := by
        rw [← lintegral_add_left hA]
        refine lintegral_congr fun v => ?_
        rw [← mul_add,h₁]
        ring
      _ = 2⁻¹ * ((∫⁻ v, weight a k v * ‖avg (len (k + 1)) W v‖ₑ ^ 2) +
          ∫⁻ v, weight a k (v - len (k + 1)) * ‖avg (len (k + 1)) W v‖ₑ ^ 2) := by
        rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left hA',h₂]
      _ ≤ 2⁻¹ * ((∫⁻ v, weight a (k + 1) v * ‖avg (len (k + 1)) W v‖ₑ ^ 2) +
          ∫⁻ v, weight a (k + 1) v * ‖avg (len (k + 1)) W v‖ₑ ^ 2) := by
        gcongr with v v
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      _ = _ := by
        rw [← two_mul,← mul_assoc,ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul]

variable [CompleteSpace H] {s : ℝ → H}

/-- Freezing the test in an average of the pairing. -/
theorem avg_pairing (hW : StronglyMeasurable W) (hE : ∀ v, ‖W v‖ ≤ E) (hs : StronglyMeasurable s)
    {K : ℝ} (hK : ∀ v, ‖s v‖ ≤ K) {h X : ℝ} (hh : 0 < h) (x : H) (v : ℝ)
    (hX : ∀ r ∈ Icc 0 h, ‖s (v + r) - x‖ ≤ X) :
    ‖avg h (fun v => ⟪s v,W v⟫_ℂ) v - ⟪x,avg h W v⟫_ℂ‖ ≤ X * E := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hi := shift_integrable hW hE v 0 h
  have hsW : StronglyMeasurable fun v => ⟪s v,W v⟫_ℂ := hs.inner hW
  have hb (v : ℝ) : ‖⟪s v,W v⟫_ℂ‖ ≤ K * E :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hK v) (hE v) (norm_nonneg _) hK₀)
  have h₁ : ⟪x,∫ r in (0:ℝ)..h, W (v + r)⟫_ℂ = ∫ r in (0:ℝ)..h, ⟪x,W (v + r)⟫_ℂ :=
    ((innerSL ℂ x).intervalIntegral_comp_comm hi).symm
  have hi' : IntervalIntegrable (fun r => ⟪x,W (v + r)⟫_ℂ) volume 0 h :=
    ⟨(innerSL ℂ x).integrable_comp hi.1,(innerSL ℂ x).integrable_comp hi.2⟩
  have h₂ : avg h (fun v => ⟪s v,W v⟫_ℂ) v - ⟪x,avg h W v⟫_ℂ =
      h⁻¹ • ∫ r in (0:ℝ)..h, ⟪s (v + r) - x,W (v + r)⟫_ℂ := by
    rw [avg,avg,inner_smul_right_eq_smul,h₁,← smul_sub,
      ← intervalIntegral.integral_sub (shift_integrable hsW hb v 0 h) hi']
    simp only [inner_sub_left]
  have h₃ := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := X * E)
    (f := fun r => ⟪s (v + r) - x,W (v + r)⟫_ℂ) fun r hr => by
      rw [uIoc_of_le hh.le] at hr
      have hx := hX r ⟨hr.1.le,hr.2⟩
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul hx (hE _) (norm_nonneg _) ((norm_nonneg _).trans hx))
  rw [sub_zero,abs_of_pos hh] at h₃
  rw [h₂,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  refine (mul_le_mul_of_nonneg_left h₃ (inv_nonneg.mpr hh.le)).trans_eq ?_
  field_simp

/-- Freezing the test in the difference of two adjacent averages. -/
theorem jump_pairing (hW : StronglyMeasurable W) (hE : ∀ v, ‖W v‖ ≤ E) (hs : StronglyMeasurable s)
    {K : ℝ} (hK : ∀ v, ‖s v‖ ≤ K) {h X : ℝ} (hh : 0 < h) (v : ℝ)
    (hX : ∀ r ∈ Icc 0 (2 * h), ‖s (v + r) - s v‖ ≤ X) :
    ‖jump h (fun v => ⟪s v,W v⟫_ℂ) v - ⟪s v,jump h W v⟫_ℂ‖ ≤ X * E := by
  have h₁ := avg_pairing hW hE hs hK hh (s v) v fun r hr => hX r ⟨hr.1,by linarith [hr.2]⟩
  have h₂ := avg_pairing hW hE hs hK hh (s v) (v + h) (X := X) fun r hr => by
    rw [add_assoc]
    exact hX (h + r) ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have h₃ : jump h (fun v => ⟪s v,W v⟫_ℂ) v - ⟪s v,jump h W v⟫_ℂ = (2:ℝ)⁻¹ •
      ((avg h (fun v => ⟪s v,W v⟫_ℂ) v - ⟪s v,avg h W v⟫_ℂ) -
        (avg h (fun v => ⟪s v,W v⟫_ℂ) (v + h) - ⟪s v,avg h W (v + h)⟫_ℂ)) := by
    rw [jump,jump,inner_smul_right_eq_smul,inner_sub_right]
    module
  rw [h₃,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith [norm_sub_le (avg h (fun v => ⟪s v,W v⟫_ℂ) v - ⟪s v,avg h W v⟫_ℂ)
    (avg h (fun v => ⟪s v,W v⟫_ℂ) (v + h) - ⟪s v,avg h W (v + h)⟫_ℂ)]

end Hilbert

end Curvature.Aggregation.LevelEstimate
