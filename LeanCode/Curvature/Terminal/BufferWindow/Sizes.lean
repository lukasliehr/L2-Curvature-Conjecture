import Curvature.Terminal.BufferWindow.Leaf
import Curvature.Terminal.WindowSize

/-!
# The norms on the leaves of a coefficient window

For `st:fd198-2:buffer-data`. On each leaf of a coefficient window the lengths of `k`, `∇k`,
`D_T T`, `∇D_T T` and `∇(nk)` are the pulled back lengths of the leaf of the development. The leaf
map preserves the volume. Hence the sum of the eleven norms of the classical buffer data is the
geometric window size.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.BufferWindow

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)
open Tensor (ofFormField)
open Terminal.WindowBounds (CoordinateWindow)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,X)
local notation "B" => Initial.basis

universe u

variable {D : MaximalData.{u}} {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X} {a b Λ ν : ℝ}
    (W : CoordinateWindow d x a b Λ ν) (r : Time.Domain.closedInterval W.lt)

variable (d) in
/-- The logarithm of the lapse on a leaf is smooth. -/
theorem log_lapse_smooth (s : J) : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ (Real.log ∘ d.leafLapse s) := fun p =>
  (Real.contDiffAt_log.mpr (d.leafLapse_positive s p).ne').comp_contMDiffAt (d.lapse_smooth s p)

/-- The acceleration has the length of the slice gradient of `log n`. -/
theorem acceleration_length (y : X) : Coulomb.vectorLength (Coulomb.Leaf.metric W.slab r)
    (Coulomb.Leaf.acceleration W.slab r) y =
      d.logGradientLength (time W r) (leafMap W r y) := by
  rw [acceleration_gradient W.slab r]
  exact gradient_length (leafMap W r) (Coulomb.Leaf.riemannian W.slab r)
    (d.space.slab.slice_metric (time W r)) (leaf_isometry W r)
    ((log_lapse_smooth d (time W r)).mdifferentiable (by simp)) y

/-- The derivative of the acceleration has the length of the derivative of the slice gradient. -/
theorem acceleration_derivative (y : X) :
    Coulomb.derivativeLength (Coulomb.Leaf.riemannian W.slab r)
      (Coulomb.Leaf.acceleration W.slab r) y =
        d.accelerationDerivativeLength (time W r) (leafMap W r y) := by
  rw [acceleration_gradient W.slab r]
  exact gradient_derivative_length (leafMap W r) (Coulomb.Leaf.riemannian W.slab r)
    (d.space.slab.slice_metric (time W r)) (leaf_isometry W r) (log_lapse_smooth d (time W r)) y

variable (hd : d.Smooth)
include hd

/-- The length of the second form. -/
theorem second_length (y : X) : Coulomb.length (Coulomb.Leaf.riemannian W.slab r)
    (Coulomb.Leaf.k W.slab r) y = d.secondLength (time W r) (leafMap W r y) :=
  (length_form _ _ y).trans (form_length (leafMap W r) _ (d.space.slab.slice_metric (time W r))
    (leaf_isometry W r) (second_induced W r hd) y)

/-- The length of the covariant derivative of the second form. -/
theorem second_derivative (y : X) : Coulomb.length (Coulomb.Leaf.riemannian W.slab r)
    (Coulomb.cov (Coulomb.Leaf.riemannian W.slab r).toSmoothMetric (Coulomb.Leaf.k W.slab r)) y =
      d.secondDerivativeLength (time W r) (leafMap W r y) := by
  have hl := (d.maximal_vacuum (time W r)).k_smooth B
  have hk : Tensor.RegularOn B ∞ (ofFormField (Coulomb.Leaf.second W.slab r)) univ := by
    rw [IsometricPullback.form (leafMap W r) (second_induced W r hd)]
    exact IsometricPullback.pull_regular (leafMap W r) B hl
  exact (length_cov_form _ hk (Coulomb.Leaf.k_smooth W.slab r) y).trans
    (form_derivative_length (leafMap W r) _ (d.space.slab.slice_metric (time W r))
      (leaf_isometry W r) (second_induced W r hd) hl y)

/-- The length of the covariant derivative of `nk`. -/
theorem lapse_second_derivative (y : X) : Coulomb.length (Coulomb.Leaf.riemannian W.slab r)
    (Coulomb.cov (Coulomb.Leaf.riemannian W.slab r).toSmoothMetric (Coulomb.Leaf.nk W.slab r)) y =
      d.lapseSecondLength (time W r) (leafMap W r y) := by
  have hl := d.lapseSecond_regular (time W r)
  have he : inducedField S₃ S₃ (leafMap W r) (d.lapseSecond (time W r)) =
      fun y => W.slab.n (r.val,y) • Coulomb.Leaf.second W.slab r y := by
    rw [← second_induced W r hd]
    rfl
  have hk : Tensor.RegularOn B ∞
      (ofFormField fun y => W.slab.n (r.val,y) • Coulomb.Leaf.second W.slab r y) univ := by
    rw [IsometricPullback.form (leafMap W r) he]
    exact IsometricPullback.pull_regular (leafMap W r) B hl
  exact (length_cov_form _ hk (Coulomb.Leaf.nk_smooth W.slab r) y).trans
    (form_derivative_length (leafMap W r) _ (d.space.slab.slice_metric (time W r))
      (leaf_isometry W r) he hl y)

variable [MeasurableSpace M] [BorelSpace M]

attribute [local instance] Temporal.Space.leaf_countable

omit hd in
/-- The leaf map preserves the volume. -/
theorem leaf_volume : (volumeMeasure (Coulomb.Leaf.riemannian W.slab r)).map (leafMap W r) =
    d.volume (time W r) :=
  IsometricPullback.volume_pushforward (leafMap W r) (Coulomb.Leaf.riemannian W.slab r)
    (d.space.slab.slice_metric (time W r)) (leaf_isometry W r) (EuclideanSpace.basisFun (Fin 3) ℝ)

omit hd in
/-- The leaf map preserves the norms of functions. -/
theorem leaf_norm {f : X → ℝ} {f' : Leaf J.toDomain t (time W r) → ℝ}
    (hf : ∀ y, f y = f' (leafMap W r y)) (p : ℝ≥0∞) :
    eLpNorm f p (volumeMeasure (Coulomb.Leaf.riemannian W.slab r)) =
      eLpNorm f' p (d.volume (time W r)) := by
  have hm : MeasurableEmbedding (leafMap W r) :=
    (leafMap W r).toHomeomorph.measurableEmbedding
  rw [← leaf_volume,hm.eLpNorm_map_measure]
  exact congrArg (fun f => eLpNorm f p _) (funext hf)

/-- **The sizes agree.** The sum of the eleven norms on the leaf at time r is the geometric window
size of the leaf. -/
theorem bounds_eq : Coulomb.Leaf.bounds W.slab r = d.geometricSize (time W r) := by
  have hR (j : ℕ) := leaf_norm W r (curvature_length W r hd j)
  have hk := leaf_norm W r (second_length W r hd)
  rw [Coulomb.Leaf.bounds,Development.geometricSize]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hR 0 2) (hR 0 3)) (hR 0 6)) (hR 1 2)) (hk ⊤)) (hk 2))
        (hk 6)) (leaf_norm W r (second_derivative W r hd) 2))
          (leaf_norm W r (acceleration_length W r) ⊤))
            (leaf_norm W r (acceleration_derivative W r) 3))
              (leaf_norm W r (lapse_second_derivative W r hd) 3)

end Curvature.Terminal.BufferWindow
