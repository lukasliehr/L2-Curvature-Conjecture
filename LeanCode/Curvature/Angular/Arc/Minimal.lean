import Curvature.Angular.Arc.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Minimality of round arcs

Part 12, Lemma 81.4 (`st:fm116-1:arc`). Regularize the argument of arccos
before differentiating. This also covers curves that hit either pole in
the middle of a smooth piece. Concatenation uses the integral of the actual
speed, and no derivative at a subdivision point enters the estimate.
-/

open MeasureTheory Metric Set Real Filter
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace Curvature.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "S" => sphere (0 : E) 1

/-- A sphere-valued curve has tangential velocity. -/
theorem sphere_velocity_orthogonal {c : ℝ → S} {v : E} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (c s : E)) v t) : ⟪(c t : E), v⟫ = 0 := by
  have he : (fun s ↦ ‖(c s : E)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by ext; simp
  have h' := h.norm_sq
  rw [he] at h'
  exact (mul_eq_zero.mp (h'.unique (hasDerivAt_const _ _))).resolve_left two_ne_zero

private theorem regularized_deriv {c : ℝ → S} {v : E} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (c s : E)) v t) (x : S)
    {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    let f := fun s ↦ arccos (k * ⟪(x : E), (c s : E)⟫)
    DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ ‖v‖ := by
  let b := ⟪(x : E), (c t : E)⟫
  have hk' : |k * b| < 1 := by
    rw [abs_mul, abs_of_pos hk.1]
    exact (mul_le_of_le_one_right hk.1.le (abs_inner_unit_le x (c t))).trans_lt hk.2
  obtain ⟨hl, hr⟩ := abs_lt.mp hk'
  have hf : HasDerivAt (fun s ↦ k * ⟪(x : E), (c s : E)⟫) (k * ⟪(x : E), v⟫) t := by
    simpa using ((hasDerivAt_const t (x : E)).inner ℝ h).const_mul k
  have hd := (hasDerivAt_arccos hl.ne' hr.ne).comp t hf
  refine ⟨hd.differentiableAt, ?_⟩
  have hden : 0 < √(1 - (k * b) ^ 2) := sqrt_pos.2 (by nlinarith)
  have hlo : (k * b) ^ 2 ≤ b ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hk.1, hk.2])
  have ht : |⟪(x : E), v⟫| ≤ √(1 - b ^ 2) * ‖v‖ := by
    have hc := abs_real_inner_le_norm ((x : E) - b • (c t : E)) v
    rw [inner_sub_left, real_inner_smul_left, sphere_velocity_orthogonal h, mul_zero,
      sub_zero, tangent_residual_norm] at hc
    exact hc
  change ‖deriv (arccos ∘ _) t‖ ≤ _
  rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_one_div, abs_of_pos hden,
    one_div, inv_mul_le_iff₀ hden, abs_mul, abs_of_pos hk.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hk.2.le).trans
    (ht.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (sub_le_sub_left hlo _))
      (norm_nonneg _)))

/-- A speed bound on the open interval controls the round distance. -/
theorem roundAngle_le_integral {a b : ℝ} (hab : a ≤ b) (c : ℝ → S)
    (hc : ContinuousOn (fun s ↦ (c s : E)) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun s ↦ (c s : E)) t)
    {B : ℝ → ℝ} (hb : ∀ t ∈ Ioo a b, ‖deriv (fun s ↦ (c s : E)) t‖ ≤ B t)
    (hi : IntervalIntegrable B volume a b) :
    roundAngle (c a) (c b) ≤ ∫ t in a..b, B t := by
  let f := fun k t ↦ arccos (k * ⟪(c a : E), (c t : E)⟫)
  have hlim : Continuous (fun k ↦ ‖f k b - f k a‖) := by unfold f; fun_prop
  have he : ‖f 1 b - f 1 a‖ = roundAngle (c a) (c b) := by
    simp [f, roundAngle, abs_of_nonneg (arccos_nonneg _)]
  rw [← he]
  apply le_of_tendsto (hlim.continuousWithinAt (x := 1) (s := Iio 1))
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with k hk
  have hreg (t) (ht : t ∈ Ioo a b) :=
    regularized_deriv (hd t ht).hasDerivAt (c a) hk
  apply norm_sub_le_integral_of_norm_deriv_le_of_le hab _ _ _ hi
  · exact continuous_arccos.comp_continuousOn
      (continuousOn_const.mul (continuousOn_const.inner hc))
  · exact fun t ht ↦ (hreg t ht).1.differentiableWithinAt
  · exact .of_forall fun t ht ↦ (hreg t ht).2.trans (hb t ht)

/-- A finite concatenation of C¹ pieces on closed intervals. The common
function fixes the joining values but the derivatives of adjacent pieces
may differ. Arbitrary extensions off the interval are allowed. -/
inductive PiecewiseC1 (c : ℝ → S) : ℝ → ℝ → Prop where
  | piece {a b : ℝ} (hab : a ≤ b) (hc : ContDiffOn ℝ 1 (fun s ↦ (c s : E)) (Icc a b)) :
      PiecewiseC1 c a b
  | join {a b d : ℝ} (h₁ : PiecewiseC1 c a b) (h₂ : PiecewiseC1 c b d) : PiecewiseC1 c a d

/-- The round length is computed in the induced metric. -/
def roundLength (c : ℝ → S) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖deriv (fun s ↦ (c s : E)) t‖

/-- Every piecewise C¹ joining curve has length at least the round angle. -/
theorem PiecewiseC1.minimality {c : ℝ → S} {a b : ℝ} (h : PiecewiseC1 c a b) :
    IntervalIntegrable (fun t ↦ ‖deriv (fun s ↦ (c s : E)) t‖) volume a b ∧
    roundAngle (c a) (c b) ≤ roundLength c a b := by
  induction h with
  | @piece a b hab hc =>
    obtain hlt | rfl := hab.lt_or_eq
    · have hcont := (hc.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).norm
      have hi : IntervalIntegrable (fun t ↦ ‖deriv (fun s ↦ (c s : E)) t‖) volume a b := by
        rw [← uIcc_of_le hab] at hcont
        apply (hcont.intervalIntegrable (μ := volume)).congr_uIoo
        rw [uIoo_of_le hab]
        intro t ht
        simp only [uIcc_of_le hab, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      refine ⟨hi, roundAngle_le_integral hab c hc.continuousOn ?_ (fun _ _ ↦ le_rfl) hi⟩
      exact fun _ ht ↦ (hc.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
    · simp [roundLength]
  | @join a b d _ _ h₁ h₂ =>
    refine ⟨h₁.1.trans h₂.1, (roundAngle_triangle _ (c b) _).trans ?_⟩
    unfold roundLength
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁.1 h₂.1]
    exact add_le_add h₁.2 h₂.2

end Curvature.Angular
