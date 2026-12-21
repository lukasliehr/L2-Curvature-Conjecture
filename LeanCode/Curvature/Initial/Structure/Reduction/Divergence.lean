import Curvature.Initial.Structure.Reduction.Divergence.Trace
import Curvature.Initial.Structure.Reduction.Leaf
import Curvature.Initial.Structure.Sources.Symmetry

/-!
# Normal divergence identity for a smooth ambient two-tensor

The second part of `st:initial-angular:reductions`. The two
tangential slots are traced intrinsically. The correction contains
the ambient derivative of the arbitrary vector field Z.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Atlas
variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false


variable (T : Tensor.Field V M 0 2) (s : ℝ) (Z : TangentField V M)

/-- Divergence of the restricted one-form by contraction in the leaf metric. -/
def testDivergence (x : level U u s) : ℝ :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite J x
  Tensor.scalarEquiv _ (Tensor.WeightedContractions.tracePair ((D.riemannian s).flat x)
    (D.testDerivative T s Z x))

theorem test_split (hT : Tensor.RegularOn (finBasis ℝ V) ∞ T U)
    (hZ : SmoothOn Z U) (x : level U u s) :
    Tensor.oneFormEquiv _ (D.divergenceTensor T x.val) (Z x.val) + D.testTrace T Z x.val =
      D.testDivergence T s Z x + D.mean x.val * twoSlots T x.val (normal g u x.val) (Z x.val) +
        D.testAmbient T Z x.val (normal g u x.val) (normal g u x.val) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite I x.val
  letI := tangent_finite J x
  let B := ((D.riemannian s).flat x).symm.toLinearMap.comp
    (Optical.bilinear (D.testDerivative T s Z x))
  let C := (D.hypersurface s).shape x
  let a := twoSlots T x.val (normal g u x.val) (Z x.val)
  have hb (v w) : D.gamma s x (B v) w = Optical.bilinear (D.testDerivative T s Z x) v w :=
    (D.riemannian s).sharp_apply _ _
  have hc (v w) : D.gamma s x (C v) w = D.theta x.val (D.incl s x v) (D.incl s x w) := by
    have H := (D.hypersurface s).shape_lower x v w
    rw [D.form_eq] at H
    exact H
  have hh (v w) : D.testAmbient T Z x.val (D.incl s x v) (D.incl s x w) =
      D.gamma s x ((B + a • C) v) w := by
    rw [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,add_apply,smul_apply,
      hb,hc,smul_eq_mul,D.testAmbient_apply,Optical.bilinear_apply,Optical.value,
      D.testDerivative_apply T s Z hT hZ]
    dsimp only [a]
    ring
  rw [← D.testAmbient_trace,testDivergence,tensor_trace (D.riemannian s),
    D.trace_split s x _ _ hh,map_add,map_smul,smul_eq_mul,mul_comm a,D.mean_eq]
  rfl

theorem normal_divergence (hT : Tensor.RegularOn (finBasis ℝ V) ∞ T U)
    (hZ : SmoothOn Z U) (x : level U u s) :
    normalAction g u (fun p => twoSlots T p (normal g u p) (Z p)) x.val =
      Tensor.oneFormEquiv _ (D.divergenceTensor T x.val) (Z x.val) - D.testDivergence T s Z x +
        (-(D.mean x.val) * twoSlots T x.val (normal g u x.val) (Z x.val) +
         twoSlots T x.val (D.alpha x.val) (Z x.val) + D.testTrace T Z x.val) := by
  have hh := D.test_split T s Z hT hZ x
  rw [D.testAmbient_apply,D.derivative_twoSlots D.open_set x.property.1 hT D.smooth_normal hZ] at hh
  unfold normalAction act alpha SmoothMetric.cov
  linear_combination -hh

theorem source_divergence (k : BilinearField I M)
    (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (hZ : SmoothOn Z U) (x : level U u s) :
    normalAction g u (fun p => D.combined k p (normal g u p) (Z p)) x.val =
      Tensor.oneFormEquiv _ (D.divergenceTensor (D.sourceTensor k) x.val) (Z x.val) -
        D.testDivergence (D.sourceTensor k) s Z x + D.sourceC k Z x.val :=
  D.normal_divergence (D.sourceTensor k) s Z (D.sourceTensor_smooth k hk) hZ x

theorem source_testOneForm (k : BilinearField I M) (x : level U u s) :
    letI := (D.embedded s).charted
    Tensor.oneFormEquiv _ (D.testOneForm (D.sourceTensor k) s Z x) = D.eta k s Z x :=
  LinearEquiv.apply_symm_apply _ _

end Curvature.Initial.LocalLevels.Data
