import Curvature.Geometry.Bochner.Scalar
import Curvature.Measure.CoordinateDensity.Scalar
import Curvature.Sobolev.ThreeSmooth

/-!
# Lengths of real and complex differentials in a global chart

For `st:fm145-1:coordinate-density`. The squared length of a covector is the inverse
metric on its real part plus the inverse metric on its imaginary part. In an
orthonormal frame this is the sum of the squared moduli. The chart differential
transforms the covector and its metric together, so the comparison of the inverse
Gram matrix gives both bounds.
-/

open Filter MeasureTheory Set Module Manifold Matrix
open scoped ENNReal ContDiff Manifold Matrix Real
noncomputable section

namespace Curvature.CoordinateDensity

open Sobolev (classicalGradient axis)

variable {𝕜 : Type*} [RCLike 𝕜]

section Fibre

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Squared metric length of a covector with values in `ℝ` or `ℂ`. -/
def covectorSq (B : V →L[ℝ] V →L[ℝ] ℝ) (α : V →L[ℝ] 𝕜) : ℝ :=
  (RCLike.reCLM.comp α) (B.inverse (RCLike.reCLM.comp α)) +
    (RCLike.imCLM.comp α) (B.inverse (RCLike.imCLM.comp α))

variable {B : V →L[ℝ] V →L[ℝ] ℝ}

theorem covectorSq_real (β : V →L[ℝ] ℝ) : covectorSq B β = β (B.inverse β) := by
  have h₁ : (RCLike.reCLM : ℝ →L[ℝ] ℝ).comp β = β := by ext v; simp
  have h₂ : (RCLike.imCLM : ℝ →L[ℝ] ℝ).comp β = 0 := by ext v; simp
  rw [covectorSq, h₁, h₂]
  simp

private theorem real_frame (hB : B.IsInvertible) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ V} (hb : Observer.OrthoFrame B.toBilinForm b) (β : V →L[ℝ] ℝ) :
    β (B.inverse β) = ∑ i, β (b i) ^ 2 := by
  have h := hb.squared (B.inverse β)
  have hc (v : V) : B (B.inverse β) v = β v := by rw [hB.self_apply_inverse]
  rw [show B.toBilinForm (B.inverse β) (B.inverse β) = β (B.inverse β) from hc _] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by rw [← hb.coord]; exact congrArg (· ^ 2) (hc _)

theorem norm_sq_parts (z : 𝕜) : ‖z‖ ^ 2 = RCLike.re z ^ 2 + RCLike.im z ^ 2 := by
  rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]
  ring

/-- In an orthonormal frame the length is the Euclidean length of the components. -/
theorem covectorSq_frame (hB : B.IsInvertible) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ V} (hb : Observer.OrthoFrame B.toBilinForm b) (α : V →L[ℝ] 𝕜) :
    covectorSq B α = ∑ i, ‖α (b i)‖ ^ 2 := by
  rw [covectorSq, real_frame hB hb, real_frame hB hb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (norm_sq_parts _).symm

variable [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- An invertible substitution in both the form and the covector preserves the length. -/
theorem covectorSq_comp {A : W →L[ℝ] W →L[ℝ] ℝ} {L : W →L[ℝ] V} (hB : B.IsInvertible)
    (hA : A.IsInvertible) (hL : Function.Surjective L) (h : ∀ u v, A u v = B (L u) (L v))
    (α : V →L[ℝ] 𝕜) : covectorSq A (α.comp L) = covectorSq B α := by
  have key (β : V →L[ℝ] ℝ) : (β.comp L) (A.inverse (β.comp L)) = β (B.inverse β) := by
    obtain ⟨z, hz⟩ := hL (B.inverse β)
    have he : A z = β.comp L := by
      ext v
      rw [h, hz, hB.self_apply_inverse]
      rfl
    rw [← he, hA.inverse_apply_self, he]
    exact congrArg β hz
  exact congrArg₂ (· + ·) (key (RCLike.reCLM.comp α)) (key (RCLike.imCLM.comp α))

end Fibre

section Length

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]

/-- The length `|df|_g` of the differential of a real or complex function. -/
def differentialLength (g : BilinearField I P) (f : P → 𝕜) (p : P) : ℝ :=
  √(covectorSq (g p) (mvfderiv I f p))

theorem differentialLength_nonneg (g : BilinearField I P) (f : P → 𝕜) (p : P) :
    0 ≤ differentialLength g f p := Real.sqrt_nonneg _

theorem differentialLength_real (g : BilinearField I P) (f : P → ℝ) (p : P) :
    differentialLength g f p = √(mvfderiv I f p ((g p).inverse (mvfderiv I f p))) :=
  congrArg Real.sqrt (covectorSq_real _)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ P] {g : BilinearField I P}

/-- The square-sum formula in any orthonormal tangent frame. -/
theorem differentialLength_frame (hg : IsRiemannian I g) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : P} {b : Basis ι ℝ (TangentSpace I p)} (hb : Observer.OrthoFrame (g p).toBilinForm b)
    (f : P → 𝕜) : differentialLength g f p = √(∑ i, ‖mvfderiv I f p (b i)‖ ^ 2) :=
  congrArg Real.sqrt (covectorSq_frame (hg.toSmoothMetric.invertible p) hb _)

end Length

variable {d : ℕ} {C : ℝ}

/-- The inverse Gram matrix compares the metric and Euclidean lengths of a covector. -/
theorem covector_bounds {h : BilinearField (𝓡 d) (X d)} (hh : IsRiemannian (𝓡 d) h)
    (hC : 1 ≤ C) (hb : Comparable h C) (y : X d) (α : X d →L[ℝ] 𝕜) :
    C⁻¹ * (∑ i, ‖α (axis i)‖ ^ 2) ≤ covectorSq (form h y) α ∧
      covectorSq (form h y) α ≤ C * ∑ i, ‖α (axis i)‖ ^ 2 := by
  have key (β : X d →L[ℝ] ℝ) :
      C⁻¹ * (∑ i, β (axis i) ^ 2) ≤ β ((form h y).inverse β) ∧
      β ((form h y).inverse β) ≤ C * ∑ i, β (axis i) ^ 2 := by
    let ξ : X d := WithLp.toLp 2 fun i => β (axis i)
    have hn : ‖ξ‖ ^ 2 = ∑ i, β (axis i) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
    have he : β ((form h y).inverse β) = ξ.ofLp ⬝ᵥ (matrix h y)⁻¹ *ᵥ ξ.ofLp := by
      refine ((metric_on hh).cometric_sum (mem_univ y) (basis d).toBasis β β).trans ?_
      have hx (i : Fin d) : β ((basis d).toBasis i) = ξ.ofLp i := by
        rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        rfl
      simp only [hx, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change (matrix h y)⁻¹ i j * ξ.ofLp i * ξ.ofLp j = _
      ring
    rw [he, ← hn]
    exact (matrix_bounds hh.symm hC hb y).2 ξ
  have hz : ∑ i, ‖α (axis i)‖ ^ 2 = (∑ i, (RCLike.reCLM.comp α) (axis i) ^ 2) +
      ∑ i, (RCLike.imCLM.comp α) (axis i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => norm_sq_parts _
  rw [hz, mul_add, mul_add]
  exact ⟨add_le_add (key _).1 (key _).1, add_le_add (key _).2 (key _).2⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (X d) H}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {g : BilinearField I P} (hg : IsRiemannian I g) (Φ : Diffeomorph (𝓡 d) I (X d) P ∞)
    {f : P → 𝕜} {y : X d}

omit [IsManifold I ∞ P] in
/-- The chain rule for the chart, evaluated on the coordinate directions. -/
theorem fderiv_chart (hf : MDifferentiableAt I 𝓘(ℝ, 𝕜) f (Φ y)) :
    fderiv ℝ (f ∘ Φ) y = (mvfderiv I f (Φ y)).comp (mfderiv (𝓡 d) I Φ y) := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp y hf (Φ.mdifferentiable (by simp) y)]
  rfl

include hg

theorem differentialLength_sq (hf : MDifferentiableAt I 𝓘(ℝ, 𝕜) f (Φ y)) :
    covectorSq (form (pullback g Φ) y) (fderiv ℝ (f ∘ Φ) y) =
      covectorSq (g (Φ y)) (mvfderiv I f (Φ y)) := by
  rw [fderiv_chart Φ hf]
  exact covectorSq_comp (hg.toSmoothMetric.invertible _)
    ((pullback_riemannian hg Φ).toSmoothMetric.invertible y)
    (Φ.mfderivToContinuousLinearEquiv (by simp) y).surjective (fun _ _ => rfl) _

/-- Both pointwise comparisons of the differentials. -/
theorem differential_bounds (hC : 1 ≤ C) (hb : Comparable (pullback g Φ) C)
    (hf : MDifferentiableAt I 𝓘(ℝ, 𝕜) f (Φ y)) :
    C ^ (-(1 / 2 : ℝ)) * differentialLength g f (Φ y) ≤ ‖classicalGradient (f ∘ Φ) y‖ ∧
      ‖classicalGradient (f ∘ Φ) y‖ ≤ C ^ (1 / 2 : ℝ) * differentialLength g f (Φ y) := by
  have hp := zero_lt_one.trans_le hC
  have h := covector_bounds (pullback_riemannian hg Φ) hC hb y (fderiv ℝ (f ∘ Φ) y)
  rw [differentialLength_sq hg Φ hf] at h
  have hn : ‖classicalGradient (f ∘ Φ) y‖ ^ 2 = ∑ i, ‖fderiv ℝ (f ∘ Φ) y (axis i)‖ ^ 2 :=
    Sobolev.gradient_norm_sq _
  rw [← hn] at h
  have h₀ : 0 ≤ covectorSq (g (Φ y)) (mvfderiv I f (Φ y)) := le_trans (by positivity) h.1
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, differentialLength]
  constructor
  · rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hp)]
    refine (Real.sqrt_le_sqrt h.2).trans_eq ?_
    rw [Real.sqrt_mul hp.le, Real.sqrt_sq (norm_nonneg _)]
  · rw [← Real.sqrt_mul hp.le]
    exact Real.le_sqrt_of_sq_le ((inv_mul_le_iff₀ hp).mp h.1)

end Curvature.CoordinateDensity
