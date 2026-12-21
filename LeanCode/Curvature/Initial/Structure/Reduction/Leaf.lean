import Curvature.Initial.Structure.Hessian.Evaluation
import Curvature.Initial.Structure.Reduction.Leaf.Regular

/-!
# Leaf derivative of the restricted ambient one-form

For `st:initial-angular:reductions` no tangency is imposed on the
second argument of the source tensor.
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

def testDerivative :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    Tensor.Field Plane (level U u s) 0 2 :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  Tensor.covariantDerivative (finBasis ℝ Plane) (D.riemannian s).toSmoothMetric
    (D.testOneForm T s Z)

theorem testDerivative_apply (hT : Tensor.RegularOn (finBasis ℝ V) ∞ T U)
    (hZ : SmoothOn Z U) (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ v w : TangentSpace J x,
    Tensor.evaluate Fin.elim0 ![v,w] (D.testDerivative T s Z x) =
      Tensor.evaluate Fin.elim0 ![D.incl s x v,D.incl s x w,Z x.val]
        (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric T x.val) -
      D.theta x.val (D.incl s x v) (D.incl s x w) *
        twoSlots T x.val (normal g u x.val) (Z x.val) +
      twoSlots T x.val (D.incl s x w) (D.metric.vectorDerivative Z x.val (D.incl s x v)) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite J x
  intro v w
  obtain ⟨A,_,rfl⟩ := prescribed x v
  obtain ⟨Y,hY,rfl⟩ := prescribed x w
  have ho := (chartAt Plane x).open_source
  have hx := mem_chart_source Plane x
  obtain ⟨O,X,hO,hm,hu,hX,he⟩ := D.extend_test s x _ ho hx Y hY
  have ht := Optical.regular_mono hT hu
  have hz := hZ.mono hu
  have hc := ((smooth_test_pair hO ht hX hz).contMDiffAt
    (hO.mem_nhds hm)).mdifferentiableAt (by simp)
  have heq : (fun q => Tensor.oneFormEquiv _ (D.testOneForm T s Z q) (Y q)) =ᶠ[𝓝 x]
      (fun p => twoSlots T p (X p) (Z p)) ∘ Subtype.val := by
    filter_upwards [he] with q hq
    rw [D.oneForm_test,hq]
    rfl
  have hd := heq.mfderiv_eq («I» := J) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ hc ((D.embedded s).inclusion_smooth.mdifferentiable (by simp) x)] at hd
  have hact : act A (fun q => Tensor.oneFormEquiv _ (D.testOneForm T s Z q) (Y q)) x =
      mvfderiv I (fun p => twoSlots T p (X p) (Z p)) x.val (D.incl s x (A x)) :=
    DFunLike.congr_fun hd (A x)
  have hy := D.tangent_extension s x Y (hY.contMDiffAt (ho.mem_nhds hx)) X
    ((hX.contMDiffAt (hO.mem_nhds hm)).mdifferentiableAt (by simp)) he (A x)
  rw [evaluate_two,testDerivative,Tensor.covariantDerivative_insert,Tensor.insert_oneForm]
  change Tensor.oneFormEquiv _ (Tensor.covAlong (finBasis ℝ Plane)
    (D.riemannian s).toSmoothMetric A (D.testOneForm T s Z) x) (Y x) = _
  rw [Tensor.covAlong_oneForm _ _ ho hx
    (Optical.regular_mono (D.testOneForm_smooth T s Z hT hZ) (subset_univ _)) hY,
    hact,D.oneForm_test,he.self_of_nhds,D.derivative_twoSlots hO hm ht hX hz,hy,
    map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,← he.self_of_nhds]
  unfold SmoothMetric.cov
  ring

end Curvature.Initial.LocalLevels.Data
