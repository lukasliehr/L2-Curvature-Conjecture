import Curvature.Sequence.ControlledCover.Continuity
import Curvature.Sequence.Bundle.Norm

/-!
# Product lengths for C¹ sections

The metric connection differentiates inner products of C¹ sections.
The actual derivative length is the same sum of squares as for
one-covariant-slot bundle tensors, independently of the local basis.
Both lengths in a controlled cover are continuous.

See `st:higher-transfer:cover`.
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence
open Harmonic (X)

local notation "I" => 𝓘(ℝ, X)
local notation "T" => TangentSpace I
local notation "R" => 𝓘(ℝ, ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V : M → Type*} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    {D : CovariantDerivative I B V} {Z : ∀ x, V x} {U : Set M} {p : M}

namespace COne

variable {g : BilinearField I M}

section Length
variable [SecondCountableTopology M]

omit [VectorBundle ℝ B V] in
theorem length_one (hg : IsRiemannian I g) (D : CovariantDerivative I B V)
    (Z : ∀ x, V x) (A : Bundle.Field X V 1) (p : M)
    (ha : ∀ v, A p (fun _ => v) = D Z p v) :
    Bundle.length hg A p = Green.derivativeLength hg D Z p := by
  letI : RiemannianBundle (fun x : M => T x) := hg.tangentMetric
  exact Bundle.length_one hg A (D Z p).toLinearMap ha (Green.tangentBasis hg p)

end Length

variable [ContMDiffVectorBundle ∞ B V I] [IsContMDiffRiemannianBundle I ∞ B V]
    (hZ : ContMDiff I ((I).prod 𝓘(ℝ,B)) 1 (T% Z))

include hZ

omit [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ B V I] in
theorem section_length_continuous : Continuous (fun x => ‖Z x‖) := by
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using!
    (ContMDiff.inner_bundle (b := id) (v := Z) (w := Z) hZ hZ).continuous.sqrt

variable [FiniteDimensional ℝ B]

omit [IsManifold I ∞ M] in
theorem metric_rule (hm : D.IsMetricCompatible)
    {W : ∀ x, V x} (hW : ContMDiff I ((I).prod 𝓘(ℝ,B)) 1 (T% W)) (x : M) (v : T x) :
    mvfderiv I (fun y => ⟪Z y,W y⟫) x v =
      ⟪D Z x v,W x⟫ + ⟪Z x,D W x v⟫ :=
  hm.mvfderiv_inner_eq (fun _ => v) (hZ.mdifferentiable one_ne_zero x)
    (hW.mdifferentiable one_ne_zero x)

omit [IsManifold I ∞ M] in
theorem norm_sq_rule (hm : D.IsMetricCompatible) (x : M) (v : T x) :
    mvfderiv I (Green.sectionSquare Z) x v = 2 * ⟪D Z x v,Z x⟫ := by
  unfold Green.sectionSquare
  rw [metric_rule hZ hm hZ,real_inner_comm (Z x),two_mul]

variable [SecondCountableTopology M]

theorem length_continuous (hg : IsRiemannian I g) (hd : Current.SmoothConnection D) :
    Continuous (Green.derivativeLength hg D Z) := by
  letI : RiemannianBundle (fun x : M => T x) := hg.tangentMetric
  letI : IsContMDiffRiemannianBundle I ∞ X (fun x : M => T x) :=
    ⟨hg.bundleMetric.inner,hg.bundleMetric.contMDiff,fun _ _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt X (fun x : M => T x) p
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let w := orthonormalizedFrame (e.localFrame b)
  obtain ⟨hw,hw'⟩ := orthonormalize_frame (e.isLocalFrameOn_localFrame_baseSet I ∞ b)
  have hc (i : Fin 3) : ContinuousOn (fun x => ‖D Z x (w i x)‖ ^ 2) e.baseSet := by
    let Y : ∀ x, V x := Current.along D (w i) Z
    have H : ContMDiffOn I ((I).prod 𝓘(ℝ,B)) 0 (T% Y) e.baseSet :=
      contMDiffOn_zero_iff.mpr (along_continuous hd hZ e.open_baseSet (hw.contMDiffOn i))
    simpa only [real_inner_self_eq_norm_sq] using!
      (ContMDiffOn.inner_bundle (E := V) (b := id) (v := Y) (w := Y) H H).continuousOn
  have hc' : ContinuousOn (Green.derivativeLength hg D Z) e.baseSet := by
    refine (continuousOn_finsetSum Finset.univ (fun i _ => hc i)).sqrt.congr ?_
    intro x hx
    let c := OrthonormalBasis.mk (hw' x hx) (hw.generating hx)
    rw [Green.derivativeLength_eq hg D Z x c]
    simp only [Current.mapLength,Current.length,c,OrthonormalBasis.coe_mk]
    rfl
  exact hc'.continuousAt (e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt X (fun x : M => T x) p))

theorem square_bound (hg : IsRiemannian I g) (hm : D.IsMetricCompatible) (x : M) :
    ‖Hilbert.ManifoldEnergy.d hg (Hilbert.ManifoldEnergy.frame hg) (Green.sectionSquare Z) x‖ ^ 2 ≤
      4 * ‖Z x‖ ^ 2 * Green.derivativeLength hg D Z x ^ 2 :=
  Green.square_bound hg (norm_sq_rule hZ hm) x

end COne
end Curvature.Sequence
