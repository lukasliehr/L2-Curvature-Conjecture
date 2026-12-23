import Curvature.Aggregation.ScalarSmoothing.Multiplier

/-!
# Sliding averages of a family of levels

For Lemma `opt:level`, step 2. The average `P_h f(v) = h⁻¹ ∫_0^h f(v+r) dr` of a bounded measurable
function is bounded by the same number. The average over `2h` is the mean of the averages at `v` and
`v+h`, and the average over `h` minus the one over `2h` is half of their difference. In a Hilbert
space the parallelogram identity relates the squares. The integral of `δ` over the windows
`(v-ℓ,v]` or `(v,v+ℓ]`, integrated in `v`, is `ℓ ∫ δ`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.LevelEstimate

section Average

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {h E : ℝ}

/-- The sliding average `h⁻¹ ∫_0^h f(v+r) dr`. -/
def avg (h : ℝ) (f : ℝ → F) (v : ℝ) : F := h⁻¹ • ∫ r in (0:ℝ)..h, f (v + r)

/-- Half of the difference of two adjacent averages. -/
def jump (h : ℝ) (f : ℝ → F) (v : ℝ) : F := (2:ℝ)⁻¹ • (avg h f v - avg h f (v + h))

omit [NormedSpace ℝ F] in
theorem shift_integrable (hf : StronglyMeasurable f) (hE : ∀ v, ‖f v‖ ≤ E) (v a b : ℝ) :
    IntervalIntegrable (fun r => f (v + r)) volume a b :=
  (intervalIntegrable_const (c := E)).mono_fun
    (hf.comp_measurable (measurable_const_add v)).aestronglyMeasurable
    (.of_forall fun _ => (hE _).trans (le_abs_self _))

/-- The average over `2h` is the mean of two adjacent averages over `h`. -/
theorem avg_double (hf : StronglyMeasurable f) (hE : ∀ v, ‖f v‖ ≤ E) (h v : ℝ) :
    avg (2 * h) f v = (2:ℝ)⁻¹ • (avg h f v + avg h f (v + h)) := by
  have h₁ : ∫ r in (0:ℝ)..2 * h, f (v + r) =
      (∫ r in (0:ℝ)..h, f (v + r)) + ∫ r in (0:ℝ)..h, f (v + h + r) := by
    have h₂ := intervalIntegral.integral_comp_add_right (a := 0) (b := h) (fun r => f (v + r)) h
    rw [zero_add,← two_mul] at h₂
    have h₃ : (fun r => f (v + h + r)) = fun r => f (v + (r + h)) :=
      funext fun r => by rw [add_assoc,add_comm h r]
    rw [h₃,h₂,intervalIntegral.integral_add_adjacent_intervals (shift_integrable hf hE v _ _)
      (shift_integrable hf hE v _ _)]
  rw [avg,avg,avg,h₁,← smul_add,smul_smul,mul_inv]

/-- The difference of the averages over `h` and `2h`. -/
theorem jump_eq (hf : StronglyMeasurable f) (hE : ∀ v, ‖f v‖ ≤ E) (h v : ℝ) :
    jump h f v = avg h f v - avg (2 * h) f v := by
  rw [avg_double hf hE,jump]
  module

theorem avg_norm_le (hh : 0 < h) (hE : ∀ v, ‖f v‖ ≤ E) (v : ℝ) : ‖avg h f v‖ ≤ E := by
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
    (f := fun r => f (v + r)) (C := E) fun r _ => hE _
  rw [sub_zero,abs_of_pos hh] at h₁
  rw [avg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  refine (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hh.le)).trans_eq ?_
  field_simp

theorem avg_measurable (hf : StronglyMeasurable f) (hh : 0 ≤ h) :
    StronglyMeasurable (avg h f) := by
  have h₁ : StronglyMeasurable fun z : ℝ × ℝ => f (z.1 + z.2) :=
    hf.comp_measurable (measurable_fst.add measurable_snd)
  have h₂ := h₁.integral_prod_right' (ν := volume.restrict (Ioc 0 h))
  have he : avg h f = fun v => h⁻¹ • ∫ r in Ioc 0 h, f (v + r) := funext fun v => by
    rw [avg,intervalIntegral.integral_of_le hh]
  rw [he]
  exact h₂.const_smul _

theorem jump_measurable (hf : StronglyMeasurable f) (hh : 0 ≤ h) :
    StronglyMeasurable (jump h f) :=
  ((avg_measurable hf hh).sub ((avg_measurable hf hh).comp_measurable
    (measurable_add_const h))).const_smul _

end Average

section Windows

variable {δ : ℝ → ℝ≥0∞} (hδ : Measurable δ) (l : ℝ)
include hδ

/-- The windows to the left of the points have the total weight `ℓ`. -/
theorem window_left : ∫⁻ v, ∫⁻ w in Ioc (v - l) v, δ w = ENNReal.ofReal l * ∫⁻ w, δ w := by
  let A : Set (ℝ × ℝ) := {z | z.2 ∈ Ioc (z.1 - l) z.1}
  have hA : MeasurableSet A := (measurableSet_lt (measurable_fst.sub_const l)
    measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have h₁ (v : ℝ) : ∫⁻ w in Ioc (v - l) v, δ w = ∫⁻ w, A.indicator (fun z => δ z.2) (v,w) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    rfl
  have h₂ (w : ℝ) : ∫⁻ v, A.indicator (fun z => δ z.2) (v,w) = ENNReal.ofReal l * δ w := by
    have h₃ : (fun v => A.indicator (fun z => δ z.2) (v,w)) =
        (Ico w (w + l)).indicator fun _ => δ w := by
      funext v
      by_cases hv : v ∈ Ico w (w + l)
      · rw [indicator_of_mem hv,indicator_of_mem]
        exact ⟨by linarith [hv.2],hv.1⟩
      · rw [indicator_of_notMem hv,indicator_of_notMem]
        exact fun h' => hv ⟨h'.2,by linarith [h'.1]⟩
    rw [h₃,lintegral_indicator measurableSet_Ico,setLIntegral_const,Real.volume_Ico,
      add_sub_cancel_left,mul_comm]
  have h₄ : AEMeasurable (Function.uncurry fun v w => A.indicator (fun z => δ z.2) (v,w))
      ((volume : Measure ℝ).prod volume) :=
    ((hδ.comp measurable_snd).indicator hA).aemeasurable
  simp only [h₁]
  rw [lintegral_lintegral_swap h₄]
  simp only [h₂]
  exact lintegral_const_mul _ hδ

/-- The windows to the right of the points have the total weight `ℓ`. -/
theorem window_right : ∫⁻ v, ∫⁻ w in Ioc v (v + l), δ w = ENNReal.ofReal l * ∫⁻ w, δ w := by
  rw [← window_left hδ l,← lintegral_add_right_eq_self
    (fun v => ∫⁻ w in Ioc (v - l) v, δ w) l]
  refine lintegral_congr fun v => ?_
  rw [add_sub_cancel_right]

end Windows

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {W : ℝ → H} {E : ℝ}

theorem square_ofReal {F : Type*} [NormedAddCommGroup F] (x : F) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]

/-- The parallelogram identity for two adjacent averages. -/
theorem jump_parallelogram (hW : StronglyMeasurable W) (hE : ∀ v, ‖W v‖ ≤ E) (h v : ℝ) :
    ‖jump h W v‖ₑ ^ 2 + ‖avg (2 * h) W v‖ₑ ^ 2 =
      2⁻¹ * (‖avg h W v‖ₑ ^ 2 + ‖avg h W (v + h)‖ₑ ^ 2) := by
  have h₁ := parallelogram_law_with_norm ℂ (avg h W v) (avg h W (v + h))
  have h₂ : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]
  rw [avg_double hW hE,jump,h₂]
  simp only [square_ofReal]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by norm_num),
    norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  congr 1
  linarith

end Hilbert

end Curvature.Aggregation.LevelEstimate
