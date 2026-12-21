import Curvature.Geometry.NormalLapse.Evolution
import Curvature.Geometry.LapseEquation.Evolution
import Curvature.Introduction.Maximal.Constraints

/-!
# Maximality, the norm of the second form, and the lapse equation

For `st:a30-smooth-trace:normal-lapse`, contract the actual second form
as for initial data. At a face the vanishing derivative of the mean
curvature follows from unique differentiation on the physical side.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open Atlas Chart
open NormalFoliation (time space)

local notation "L" => Harmonic.X
local notation "S" => 𝓘(ℝ,Harmonic.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace Harmonic.X N] [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N L}
    {s : ℝ} {x : N} [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,Harmonic.X) ∞ N]
    (P : Product (V := Harmonic.X) I g J t X)

/-- The trace in the metric of each embedded leaf, pulled back by its label map. -/
def Product.Maximal : Prop :=
  ∀ r : J, ∀ x, Initial.trace (P.slice_metric r.property) (P.second r) x = 0

namespace Patch
variable (C : Patch I g J t X χ)

theorem mean_eq (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W) :
    NormalFoliation.mean C.h (NormalFoliation.k C.n C.B) (s,χ x) =
      Initial.trace (P.slice_metric hs) (P.second s) x := by
  let b := Initial.basis
  rw [C.block.mean_coordinates hw b,Initial.trace_components _ _ (coordinateBasis hχ hx b)]
  rw [Initial.inverseGram,(P.slice_metric hs).gram_in_chart hχ hx]
  simp only [C.spatial _ hs _ hx hw,C.second P hχ hs hx hw,coefficients_apply hχ hx,
    coordinateBasis_apply]

theorem normSq_eq (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W) :
    NormalFoliation.normSq C.h (NormalFoliation.k C.n C.B) (s,χ x) =
      Initial.normSq (P.slice_metric hs) (P.second s) x := by
  let b := Initial.basis
  rw [C.block.normSq_coordinates hw b,Initial.normSq_components _ _ (coordinateBasis hχ hx b)]
  rw [Initial.inverseGram,(P.slice_metric hs).gram_in_chart hχ hx]
  simp only [C.block.raised_coordinates hw b,C.spatial _ hs _ hx hw,C.second P hχ hs hx hw,
    coefficients_apply hχ hx,
    coordinateBasis_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem maximal_deriv (hH : P.Maximal) (hχ : χ ∈ maximalAtlas S ∞ N)
    (hs : s ∈ J.carrier) (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W) :
    fderiv ℝ (NormalFoliation.mean C.h (NormalFoliation.k C.n C.B)) (s,χ x) (time L) = 0 := by
  let F := NormalFoliation.mean C.h (NormalFoliation.k C.n C.B)
  have hc : DifferentiableAt ℝ F (s,χ x) :=
    (C.block.mean_smooth.contDiffAt (C.block.isOpen.mem_nhds hw)).differentiableAt (by simp)
  have he : (fun r => F (r,χ x)) =ᶠ[𝓝[J.carrier] s] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,C.time_mem hw] with r hr hu
    exact (C.mean_eq P hχ hr hx hu).trans (hH ⟨r,hr⟩ x)
  have hd := (NormalFoliation.time_derivative hc).hasDerivWithinAt
    (s := J.carrier) |>.congr_of_eventuallyEq_of_mem he.symm hs
  exact (hd.derivWithin (J.uniqueDiff _ hs)).symm.trans
    ((hasDerivAt_const s (0:ℝ)).hasDerivWithinAt.derivWithin (J.uniqueDiff _ hs))

theorem lapse_equation (hV : P.metric.toSmoothMetric.Vacuum) (hH : P.Maximal)
    (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W) :
    NormalFoliation.laplacian C.h C.n (s,χ x) =
      Initial.normSq (P.slice_metric hs) (P.second s) x * Product.n I g t X s x := by
  rw [C.block.maximal_lapse_of_deriv hw (C.vacuum P hV hs hx hw)
    (C.maximal_deriv P hH hχ hs hx hw),C.normSq_eq P hχ hs hx hw,C.lapse _ hs _ hx hw,mul_comm]

end Patch
end Curvature.NormalLapse
