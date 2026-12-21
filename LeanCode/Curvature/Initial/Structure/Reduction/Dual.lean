import Curvature.Initial.Structure.Reduction.Divergence
import Curvature.Initial.Structure.Reduction.Dual.Trace

/-!
# The lapse source identity with intrinsic divergence

In `st:initial-angular:reductions` the leaf one-form is evaluated
on the included tangent vector, while the other test vector can be
any smooth ambient field. Its metric dual has the same divergence
as the contracted covariant derivative.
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


variable (k : BilinearField 𝓘(ℝ,V) M) (s : ℝ) (Z : TangentField V M)

theorem testDivergence_eq_divForm (T : Tensor.Field V M 0 2)
    (hT : Tensor.RegularOn (finBasis ℝ V) ∞ T U)
    (hZ : SmoothOn Z U) (x : level U u s) :
    letI := (D.embedded s).charted
    D.testDivergence T s Z x =
      D.divForm s (fun q => Tensor.oneFormEquiv _ (D.testOneForm T s Z q)) x := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  exact Reduction.trace_dual (D.riemannian s) isOpen_univ (mem_univ x)
    (D.testOneForm_smooth T s Z hT hZ)

theorem source_divForm (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (hZ : SmoothOn Z U) (x : level U u s) :
    letI := (D.embedded s).charted
    D.testDivergence (D.sourceTensor k) s Z x = D.divForm s (D.eta k s Z) x :=
  letI := (D.embedded s).charted
  (D.testDivergence_eq_divForm s Z _ (D.sourceTensor_smooth k hk) hZ x).trans
    (congrArg (fun β => D.divForm s β x) (funext fun q => D.source_testOneForm s Z k q))

theorem source_normal_identity (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (hZ : SmoothOn Z U) (x : level U u s) :
    letI := (D.embedded s).charted
    normalAction g u (fun p => D.combined k p (normal g u p) (Z p)) x.val =
      Tensor.oneFormEquiv _ (D.divergenceTensor (D.sourceTensor k) x.val) (Z x.val) -
        D.divForm s (D.eta k s Z) x + D.sourceC k Z x.val :=
  letI := (D.embedded s).charted
  (D.source_divergence s Z k hk hZ x).trans
    (congrArg (fun a => Tensor.oneFormEquiv _ (D.divergenceTensor (D.sourceTensor k) x.val)
      (Z x.val) - a + D.sourceC k Z x.val) (D.source_divForm k s Z hk hZ x))

end Curvature.Initial.LocalLevels.Data
