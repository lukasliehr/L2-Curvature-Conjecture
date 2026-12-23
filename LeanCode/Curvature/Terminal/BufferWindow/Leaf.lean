import Curvature.Coulomb.Data.Buffer
import Curvature.Coulomb.Data.NormalFermi
import Curvature.Terminal.BufferWindow.Lengths
import Curvature.Terminal.BufferWindow.Product
import Curvature.Terminal.Relabel

/-!
# The leaves of a coefficient window

For `st:fd198-2:buffer-data`. On the leaf at time r of the product `-n²dt² + g(t)` over `[a,b]` the
map `Y_r = X_r ∘ x⁻¹` is an isometry onto the leaf of the development. The second form of the
product is the pulled back second form, with trace zero. The acceleration `D_T T` is the gradient of
`log n`. The eleven norms on the leaf of the product are the ones of the geometric window size.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.BufferWindow

open Bel (ChartPoint)
open Harmonic (X volumeMeasure)
open LowReference (chart_fields)
open Sobolev (axis)
open Temporal (Leaf inclusion)
open Terminal.WindowBounds (CoordinateWindow coordinateProduct formMap formMap_components
  second_shape)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,X)
local notation "B" => Initial.basis

/-! ### The acceleration of a normal product -/

section Product

variable {J : Time.Domain} (P : SlabMetric J) (r : J)

/-- The acceleration `D_T T` of the normal curves is the gradient of `log n` on each leaf. -/
theorem acceleration_gradient : Coulomb.Leaf.acceleration P r =
    gradient S₃ (Coulomb.Leaf.metric P r) fun y : X => Real.log (P.n (r.val,y)) := by
  funext y
  refine (Coulomb.Leaf.riemannian P r).toSmoothMetric.nondegenerate y
    (ContinuousLinearMap.ext fun u => ?_)
  have hn := (P.n_pos (Coulomb.Leaf.slab_mem P r y)).ne'
  have hd : DifferentiableAt ℝ (fun y : X => P.n (r.val,y)) y :=
    (P.smooth_n.spatial r.property).differentiable (by simp) y
  refine Eq.trans ?_ ((Coulomb.Leaf.riemannian P r).toSmoothMetric.gradient_pairing _ y u).symm
  rw [mvfderiv,mfderiv_eq_fderiv,fderiv.log hd hn]
  change _ = (P.n (r.val,y))⁻¹ * fderiv ℝ (fun y : X => P.n (r.val,y)) y u
  rw [Coulomb.Leaf.lapse_space P r y u,inv_mul_cancel_left₀ hn]

end Product

section Development

universe u

variable {D : MaximalData.{u}} {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X} {a b Λ ν : ℝ}

/-- The normal product of a smooth development in the coordinates of a chart of the labels. -/
theorem coordinate_product (hd : d.Smooth) :
    NormalLapse.Product (V := X) I h J.toDomain t (coordinateProduct F x) :=
  (d.smooth_product hd).2.1.relabel x.symm

variable (W : CoordinateWindow d x a b Λ ν)

/-- A time of the window as a time of the development. -/
def time (r : Time.Domain.closedInterval W.lt) : J := ⟨r.val,W.subset r.property⟩

/-- The leaf map `Y_r = X_r ∘ x⁻¹` at a time of the window. -/
def leafMap (r : Time.Domain.closedInterval W.lt) :
    X ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ Leaf J.toDomain t (time W r) := x.symm.trans (d.slice (time W r))

variable (r : Time.Domain.closedInterval W.lt)

/-- The leaf map is an isometry onto the leaf. -/
theorem leaf_isometry : inducedField S₃ S₃ (leafMap W r)
    (inducedField S₃ I (inclusion J.toDomain t (time W r)) h) = Coulomb.Leaf.metric W.slab r :=
  (chart_fields d x (time W r)).1.symm

variable (hd : d.Smooth)
include hd

/-- The vacuum equation on the window. -/
theorem vacuum : W.slab.lorentzian.toSmoothMetric.Vacuum :=
  window_vacuum (coordinate_product hd) W.subset W.slab (fun _ hz => W.slab_metric hz) d.vacuum

/-- The curvature and its covariant derivative have the observer lengths of the development. -/
theorem curvature_length (j : ℕ) (y : X) : Coulomb.Leaf.curvatureLength W.slab r j y =
    d.jetLength (time W r) j (leafMap W r y) :=
  window_curvature (coordinate_product hd) W.subset W.slab (fun _ hz => W.slab_metric hz) j r y

/-- The second form of the product is the pulled back second form of the leaf. -/
theorem second_eq : Coulomb.Leaf.second W.slab r = LowReference.chartSecond d x r := by
  funext y
  have he : components (Coulomb.Leaf.second W.slab r) y =
      components (LowReference.chartSecond d x r) y := by
    ext i j
    have hz : ((r.val,y) : ChartPoint) ∈ LowReference.window a b := ⟨r.property,mem_univ _⟩
    refine (Coulomb.Leaf.secondArray_apply W.slab r y i j).symm.trans ?_
    exact (second_shape W.slab (z := (r.val,y)) hz i j).trans (W.shape_second hz hd i j)
  have h₁ := formMap_components (Coulomb.Leaf.second W.slab r) y
  rw [he,formMap_components] at h₁
  exact h₁.symm

theorem second_induced : inducedField S₃ S₃ (leafMap W r) (d.space.spacelike (time W r)).k =
    Coulomb.Leaf.second W.slab r :=
  (chart_fields d x (time W r)).2.1.symm.trans (second_eq W r hd).symm

/-- The leaves of the window are maximal. -/
theorem trace_zero (y : X) : Coulomb.traceForm (Coulomb.Leaf.riemannian W.slab r)
    (Coulomb.Leaf.k W.slab r) y = 0 := by
  refine (trace_form _ _ y).trans ?_
  rw [Relabel.trace (leafMap W r) (Coulomb.Leaf.riemannian W.slab r)
    (d.space.slab.slice_metric (time W r)) (leaf_isometry W r) (second_induced W r hd)]
  exact d.maximal _ _

end Development

end Curvature.Terminal.BufferWindow
