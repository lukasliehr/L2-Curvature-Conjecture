import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Background results for the fixed bands

Remark `st:a20-fixed-bands:background`. The six items are facts of the library. They are stated here
in the form in which the provisional prefixes use them: isometries and volumes with the bound of
`L¹` by `L²`, Tonelli's theorem, dominated convergence, continuity within an interval, the volume of
balls in `ℝ³`, and the completeness of the Lebesgue spaces.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strategy.Provisional.Background

/-! ### Item 1: isometries and finite measures -/

section Isometry
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A linear isometric equivalence of finite dimensional real inner product spaces preserves the
volume. -/
theorem isometry_volume (e : E ≃ₗᵢ[ℝ] F) : MeasurePreserving e volume volume :=
  e.measurePreserving

end Isometry

section Finite
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {h : X → E}

/-- `e₁(h;μ) ≤ e₂(h;μ)μ(X)^{1/2}`. -/
theorem one_le_two_univ (hh : AEStronglyMeasurable h μ) :
    eLpNorm h 1 μ ≤ eLpNorm h 2 μ * μ univ ^ (1/2 : ℝ) := by
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hh).trans_eq ?_
  congr 2
  norm_num

/-- On a set of finite measure a square integrable function is integrable, and its norm in `L¹` is
at most `μ(A)^{1/2}` times its norm in `L²`, in the extended and in the real numbers. -/
theorem one_le_two_set {A : Set X} (hA : μ A < ⊤) (hh : MemLp h 2 (μ.restrict A)) :
    MemLp h 1 (μ.restrict A) ∧
      eLpNorm h 1 (μ.restrict A) ≤ eLpNorm h 2 (μ.restrict A) * μ A ^ (1/2 : ℝ) ∧
        (eLpNorm h 1 (μ.restrict A)).toReal ≤
          √(μ A).toReal * (eLpNorm h 2 (μ.restrict A)).toReal := by
  have hb := one_le_two_univ hh.1
  rw [Measure.restrict_apply_univ] at hb
  have ht : eLpNorm h 2 (μ.restrict A) * μ A ^ (1/2 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top hh.2 (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA.ne)
  refine ⟨⟨hh.1,hb.trans_lt ht⟩,hb,(ENNReal.toReal_mono ht.ne hb).trans_eq ?_⟩
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow,mul_comm]

end Finite

/-! ### Item 2: Tonelli's theorem -/

section Tonelli
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite ν] {h : X × Y → ℝ≥0∞}

/-- Tonelli's theorem for a measurable function up to null sets and an s-finite second measure. -/
theorem tonelli (hh : AEMeasurable h (μ.prod ν)) :
    ∫⁻ z, h z ∂(μ.prod ν) = ∫⁻ x, ∫⁻ y, h (x,y) ∂ν ∂μ := lintegral_prod h hh

/-- The inner integral of a jointly measurable function is measurable. -/
theorem tonelli_measurable (hh : Measurable h) : Measurable fun x => ∫⁻ y, h (x,y) ∂ν :=
  hh.lintegral_prod_right'

end Tonelli

/-! ### Item 3: dominated convergence -/

/-- Dominated convergence of Bochner integrals with values in a real Banach space. -/
theorem dominated {X B : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {F : ℕ → X → B} {f : X → B} {G : X → ℝ}
    (hG : Integrable G μ) (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ G x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence G hF hG hb hl

/-! ### Item 4: continuity within an interval -/

section Interval
variable {S q : ℝ}

/-- Continuity within `[0,S]` in terms of ε and δ. -/
theorem within_iff {f : ℝ → ℝ} : ContinuousWithinAt f (Icc 0 S) q ↔
    ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 S, |r - q| < δ → |f r - f q| < ε := by
  rw [Metric.continuousWithinAt_iff]
  simp only [Real.dist_eq]

/-- The same condition for a continuous function on the subtype `[0,S]`. -/
theorem subtype_epsilon {f : Icc 0 S → ℝ} (hf : Continuous f) (q : Icc 0 S) :
    ∀ ε > 0, ∃ δ > 0, ∀ r : Icc 0 S, |r.val - q.val| < δ → |f r - f q| < ε := fun ε hε => by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hf.continuousAt ε hε
  exact ⟨δ,hδ,fun r hr => h (by rwa [Subtype.dist_eq,Real.dist_eq])⟩

/-- An eventual upper bound passes to the limit of a sequence. -/
theorem limit_le {z : ℕ → ℝ} {l b : ℝ} (hz : Tendsto z atTop (𝓝 l)) (hb : ∀ᶠ j in atTop, z j ≤ b) :
    l ≤ b := le_of_tendsto hz hb

end Interval

/-! ### Item 5: balls in `ℝ³` -/

section Ball
variable (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ)

/-- The volume of the open and of the closed ball is `max(R,0)³4π/3`, for every real R. -/
theorem ball_volume :
    volume (Metric.ball x R) = ENNReal.ofReal R ^ 3 * ENNReal.ofReal (4 * Real.pi / 3) ∧
      volume (Metric.closedBall x R) = ENNReal.ofReal R ^ 3 * ENNReal.ofReal (4 * Real.pi / 3) := by
  have hp : Real.pi * 4 / 3 = 4 * Real.pi / 3 := by ring
  rw [EuclideanSpace.volume_ball_fin_three,EuclideanSpace.volume_closedBall_fin_three,hp]
  exact ⟨rfl,rfl⟩

/-- The real volumes are the same finite expressions. -/
theorem ball_volume_real : volume.real (Metric.ball x R) = max R 0 ^ 3 * (4 * Real.pi / 3) ∧
    volume.real (Metric.closedBall x R) = max R 0 ^ 3 * (4 * Real.pi / 3) := by
  have h : (ENNReal.ofReal R ^ 3 * ENNReal.ofReal (4 * Real.pi / 3)).toReal =
      max R 0 ^ 3 * (4 * Real.pi / 3) := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal',
      ENNReal.toReal_ofReal (by positivity)]
  rw [Measure.real,Measure.real,(ball_volume x R).1,(ball_volume x R).2]
  exact ⟨h,h⟩

end Ball

/-! ### Item 6: Lebesgue spaces -/

section Lebesgue
variable {X E : Type*} [MeasurableSpace X] (μ : Measure X) [NormedAddCommGroup E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The Lebesgue spaces of a complete normed group are complete. -/
theorem lebesgue_complete [CompleteSpace E] : CompleteSpace (Lp E p μ) := inferInstance

/-- They are normed spaces over the field of a normed space `E`. -/
abbrev lebesgueSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] : NormedSpace 𝕜 (Lp E p μ) :=
  inferInstance

/-- The Bochner space `L^p(dt|_I;L^q(dx))` over a time interval is a Banach space. -/
theorem mixed_complete [CompleteSpace E] (q : ℝ≥0∞) [Fact (1 ≤ q)] (I : Set ℝ) :
    CompleteSpace (Lp (Lp E q μ) p (volume.restrict I)) := inferInstance

/-- The norm of the mixed space is a norm over the scalars of `E`. -/
abbrev mixedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (I : Set ℝ) : NormedSpace 𝕜 (Lp (Lp E q μ) p (volume.restrict I)) := inferInstance

end Lebesgue
end Curvature.Strategy.Provisional.Background
