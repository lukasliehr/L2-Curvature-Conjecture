import Curvature.Geometry.RicciCoordinates.Identity
import Curvature.Geometry.RicciCoordinates.Metric

/-!
# Coordinate Ricci as the geometric trace

Definition 17.18, `st:fm019-1:coordinate-ricci`. The two curvature
directions are the first two arguments of `Chart.curvatureOp`, and the
last vector is the input. The first direction and the output are traced
using the standard basis of the open coordinate model.
-/

open Filter Module Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.RicciCoordinates

variable {d : ℕ} {g : X d → Mat d} {Ω : Set (X d)} {x : X d}
    (hg : Metric₂ g Ω) (hs : ContDiffOn ℝ ∞ g Ω) (hx : x ∈ Ω)

include hg hs hx

theorem Γ_chart_part (p k i j : Fin d) :
    part p (Γ g k i j) x =
      fderiv ℝ (Chart.christoffel (field g)) x (axis p) (axis i) (axis j) k := by
  let P : X d →L[ℝ] ℝ := EuclideanSpace.proj k
  let A := Chart.christoffel (field g)
  have he : Γ g k i j =ᶠ[𝓝 x] P ∘ (fun y => A y (axis i) (axis j)) := by
    filter_upwards [hg.isOpen.mem_nhds hx] with y hy using Γ_chart hg hs hy k i j
  have ha : DifferentiableAt ℝ A x := ((chart_metric hg hs).smooth_christoffel.contDiffAt
    (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd := P.hasFDerivAt.comp x (Chart.hasFDerivAt_eval
    (Chart.hasFDerivAt_eval ha.hasFDerivAt (axis i)) (axis j))
  rw [part, he.fderiv_eq, hd.fderiv]
  rfl

theorem Γ_action (k i : Fin d) (v : X d) :
    Chart.christoffel (field g) x (axis i) v k = ∑ a, Γ g k i a x * v a := by
  let P : X d →L[ℝ] ℝ := EuclideanSpace.proj k
  let A := Chart.christoffel (field g) x (axis i)
  change P (A v) = _
  conv_lhs => rw [← (basis d).sum_repr v]
  simp only [map_sum, map_smul, basis_apply, basis_repr, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Γ_chart hg hs hx, mul_comm]
  rfl

theorem curvature_entry (k j p i : Fin d) :
    Chart.curvatureOp (Chart.christoffel (field g)) x (axis p) (axis i) (axis j) k =
      part p (Γ g k i j) x - part i (Γ g k p j) x +
      (∑ a, Γ g k p a x * Γ g a i j x) - (∑ a, Γ g k i a x * Γ g a p j x) := by
  rw [Chart.curvatureOp_apply]
  simp only [PiLp.sub_apply, PiLp.add_apply, ← Γ_chart_part hg hs hx]
  rw [Γ_action hg hs hx k p, Γ_action hg hs hx k i]
  have h₁ (a : Fin d) := Γ_chart hg hs hx a i j
  have h₂ (a : Fin d) := Γ_chart hg hs hx a p j
  simp only [← h₁, ← h₂]
  ring

theorem ricci_chart (i j : Fin d) :
    ricci g x i j = Chart.ricci (field g) x (axis i) (axis j) := by
  change _ = Chart.traceL (E := X d) (Chart.ricciEnd (field g) x (axis i) (axis j))
  rw [Chart.traceL_eq_sum _ (basis d)]
  simp only [basis_repr, basis_apply, Chart.ricciEnd_apply, curvature_entry hg hs hx,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ricci, Matrix.of_apply]

end Curvature.RicciCoordinates
