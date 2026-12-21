import Curvature.Harmonic.Finish.Coefficient.Gradient
import Curvature.Harmonic.MetricChange.Norms

/-!
# The rescaled metric tends to the identity

Step 1 of `sc:harmonic:positive-radius`. On the fixed radius-four ball
the ordered first and second derivatives acquire one and two factors
of the length scale. The mean-value estimate at the centre supplies
one factor also for the undifferentiated error.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.PositiveRadius

open Extension.Ball.Density
open RicciCoordinates (Mat)
open MetricChange (ballPower constant_two targetSize)

variable {f g : X → Mat 3} {x : X} {r R m₁ m₂ : ℝ}

private theorem dilation_arrays (hf : ContDiffAt ℝ ∞ f (r • x)) :
    D₁ (fun z => f (r • z)) x = r • D₁ f (r • x) ∧
    D₂ (fun z => f (r • z)) x = r^2 • D₂ f (r • x) := by
  let L : X →L[ℝ] X := r • ContinuousLinearMap.id ℝ X
  have hd : fderiv ℝ (L : X → X) = fun _ => L := funext fun _ => L.fderiv
  have hL : H L x = 0 := by rw [H, hd]; simp
  have hf' : ContDiffAt ℝ ∞ f (L x) := hf
  constructor
  · change first (fderiv ℝ (f ∘ L) x) = _
    rw [fderiv_comp _ (df hf') L.differentiableAt, L.fderiv]
    exact PiLp.ext fun i => map_smul (fderiv ℝ f (r • x)) r (Sobolev.axis i)
  · refine PiLp.ext fun i => PiLp.ext fun j => ?_
    change H (f ∘ L) x (Sobolev.axis i) (Sobolev.axis j) =
      r^2 • H f (L x) (Sobolev.axis i) (Sobolev.axis j)
    rw [H_comp hf' L.contDiff.contDiffAt, L.fderiv, hL, sq, mul_smul]
    simp [L]

theorem dilation_mem (hr : 0 < r) (hrR : r ≤ R) (hx : x ∈ ball (0 : X) 4) :
    r • x ∈ Metric.closedBall (0 : X) (4*R) := by
  rw [mem_ball, dist_zero_right] at hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
  exact mul_le_mul hx.le hrR hr.le (by norm_num)

/-- A real upper bound, with the volume factor kept only on the L² terms. -/
def dilationBound (m₁ m₂ r : ℝ) : ℝ :=
  let V := ballPower 4 (1/2)
  4*r*m₁ + (V*(4*r*m₁) + V*(r*m₁) + V*(r^2*m₂))

theorem dilationBound_zero (m₁ m₂ : ℝ) : dilationBound m₁ m₂ 0 = 0 := by
  simp [dilationBound]

theorem dilationBound_continuous (m₁ m₂ : ℝ) : Continuous (dilationBound m₁ m₂) := by
  unfold dilationBound
  fun_prop

private theorem increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {C : ℝ} {S : Set X} {y z : X} (hs : Convex ℝ S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (hb : ∀ x ∈ S, ‖D₁ f x‖ ≤ C)
    (hy : y ∈ S) (hz : z ∈ S) : ‖f z - f y‖ ≤ C * ‖z - y‖ := by
  have hc := (norm_nonneg _).trans (hb y hy)
  exact GeometryBackground.mean_value hs (fun _ hx => df (hf _ hx))
    (fun x hx => ContinuousLinearMap.opNorm_le_bound _ hc fun v =>
      (norm_apply_le_first _ _).trans (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _))) hy hz

theorem beta_bound (hr : 0 < r) (hrR : r ≤ R) (hf₀ : f 0 = 1)
    (hf : ∀ y ∈ Metric.closedBall (0 : X) (4*R), ContDiffAt ℝ ∞ f y)
    (h₁ : ∀ y ∈ Metric.closedBall (0 : X) (4*R), ‖D₁ f y‖ ≤ m₁)
    (h₂ : ∀ y ∈ Metric.closedBall (0 : X) (4*R), ‖D₂ f y‖ ≤ m₂)
    (he : EqOn g (fun z => f (r • z)) (ball 0 4)) :
    Finish.beta g ≤ ENNReal.ofReal (dilationBound m₁ m₂ r) := by
  let u := fun z : X => f (r • z)
  have hR := hr.trans_le hrR
  have hz : (0 : X) ∈ Metric.closedBall 0 (4*R) := Metric.mem_closedBall_self (by positivity)
  have hm₁ := (norm_nonneg _).trans (h₁ _ hz)
  have hm₂ := (norm_nonneg _).trans (h₂ _ hz)
  have h₀ (z : X) (hz' : z ∈ ball (0 : X) 4) : ‖(u - 1) z‖ ≤ 4*r*m₁ := by
    have hu := increment (convex_closedBall (0 : X) (4*R)) hf h₁ hz (dilation_mem hr hrR hz')
    rw [hf₀, sub_zero, norm_smul, Real.norm_of_nonneg hr.le] at hu
    rw [mem_ball, dist_zero_right] at hz'
    exact hu.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz'.le hr.le)
      hm₁).trans_eq (by ring))
  have h₁' (z : X) (hz' : z ∈ ball (0 : X) 4) : ‖D₁ u z‖ ≤ r*m₁ := by
    have ht := dilation_mem hr hrR hz'
    unfold u
    rw [(dilation_arrays (hf _ ht)).1, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (h₁ _ ht) hr.le
  have h₂' (z : X) (hz' : z ∈ ball (0 : X) 4) : ‖D₂ u z‖ ≤ r^2*m₂ := by
    have ht := dilation_mem hr hrR hz'
    unfold u
    rw [(dilation_arrays (hf _ ht)).2, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h₂ _ ht) (sq_nonneg _)
  have hb : Finish.beta g ≤ targetSize (ball 0 4) (g - 1) := by
    rw [Finish.beta, add_comm]
    exact add_le_add le_rfl (Finish.h2_le_sum _ _)
  apply hb.trans
  rw [MetricChange.targetSize_congr isOpen_ball
    (show EqOn (g - 1) (u - 1) (ball 0 4) from fun _ hx => congrArg (· - 1) (he hx))]
  have htop : eLpNorm (u - 1) ⊤ (volume.restrict (ball 0 4)) ≤ ENNReal.ofReal (4*r*m₁) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem measurableSet_ball).mono h₀)
  have hv := MetricChange.ballPower_nonneg 4 (1/2)
  unfold targetSize dilationBound
  dsimp only
  rw [Finish.D₁_sub_one, Finish.D₂_sub_one, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity)]
  simp only [ENNReal.ofReal_mul hv]
  exact add_le_add htop (add_le_add (add_le_add
    (constant_two (Subset.refl _) h₀ measurableSet_ball)
    (constant_two (Subset.refl _) h₁' measurableSet_ball))
    (constant_two (Subset.refl _) h₂' measurableSet_ball))

end Curvature.Harmonic.PositiveRadius
