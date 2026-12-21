import Curvature.Graph.MaximalTangency
import Curvature.Graph.ExactH.Intrinsic
import Curvature.Introduction.Development

/-!
# Graph coordinates for the local clock comparison

For Step 2 of `st:P0-match:causal:local`, distinguish the common
coordinates of the graphs from an ambient chart on each spacetime.
The coordinate change pushes the graph tangent vectors and their
covariant derivatives into that ambient chart.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold

noncomputable section

namespace Curvature.Registration.HitTangency

open Harmonic (X)
open Sobolev (axis)
open Einstein (spacetime point)
open Graph (MetricField directE directH)
open Chart (christoffel)

local notation "Y" => Einstein.X

def graph (f : X → ℝ) (x : X) : Y := point (f x) x

variable {f : X → ℝ} {x : X}

theorem graph_smooth (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (graph f) x :=
  spacetime.contDiff.contDiffAt.comp (f := Graph.graph f) x (hf.prodMk contDiffAt_id)

theorem graph_derivative (hf : ContDiffAt ℝ ∞ f x) (v : X) :
    fderiv ℝ (graph f) x v = spacetime (fderiv ℝ f x v,v) := by
  have hd := hf.differentiableAt (by simp)
  have he : graph f = spacetime ∘ Graph.graph f := rfl
  rw [he,fderiv_comp _ spacetime.differentiableAt
    (show DifferentiableAt ℝ (Graph.graph f) x from hd.prodMk differentiableAt_id),
    ContinuousLinearMap.comp_apply,Graph.graph_derivative hd,spacetime.hasFDerivAt.fderiv]
  rfl

theorem direct_smooth (hf : ContDiffAt ℝ ∞ f x) (j : Fin 3) :
    DifferentiableAt ℝ (fun y => directE (fderiv ℝ f y) j) x := by
  have hd := (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableAt (by simp)
  exact spacetime.differentiableAt.comp x
    ((hd.clm_apply (differentiableAt_const (axis j))).prodMk (differentiableAt_const (axis j)))

theorem direct_acceleration (hf : ContDiffAt ℝ ∞ f x) (G : MetricField) (i j : Fin 3) :
    fderiv ℝ (fun y => directE (fderiv ℝ f y) j) x (axis i) +
      christoffel G (graph f x) (fderiv ℝ (graph f) x (axis i)) (directE (fderiv ℝ f x) j) =
    fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) • axis 0 +
      christoffel G (graph f x) (directE (fderiv ℝ f x) i) (directE (fderiv ℝ f x) j) := by
  have hx : ContDiffAt ℝ 2 f x := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have h := Graph.tangent_derivative (G := G) (Z := spacetime) spacetime.contDiff.contDiffAt hx i j
  simp only [Graph.direct_tangent,Graph.direct_second] at h
  rw [graph_derivative hf]
  exact h

def pushed (φ : Y → Y) (f : X → ℝ) (j : Fin 3) (y : X) : Y :=
  fderiv ℝ φ (graph f y) (directE (fderiv ℝ f y) j)

variable {G A : MetricField} {φ : Y → Y} {W U V : Set Y}
    (P : Chart.MetricPullbackOn φ G A W U V)

include P in
theorem pushed_diff (hx : graph f x ∈ W) (hf : ContDiffAt ℝ ∞ f x) (j : Fin 3) :
    DifferentiableAt ℝ (pushed φ f j) x :=
  (((P.contDiffAt_fderiv hx).differentiableAt (by simp)).comp x
    ((graph_smooth hf).differentiableAt (by simp))).clm_apply (direct_smooth hf j)

include P in
theorem pushed_deriv (hx : graph f x ∈ W) (hf : ContDiffAt ℝ ∞ f x) (i j : Fin 3) :
    fderiv ℝ (pushed φ f j) x (axis i) +
      christoffel A (φ (graph f x)) (pushed φ f i x) (pushed φ f j x) =
    fderiv ℝ φ (graph f x) (fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) • axis 0 +
      christoffel G (graph f x) (directE (fderiv ℝ f x) i) (directE (fderiv ℝ f x) j)) := by
  have h := P.along_change (f := graph f) (B := pushed φ f j) hx
    ((graph_smooth hf).differentiableAt (by simp)) (direct_smooth hf j)
    (Eventually.of_forall fun _ => rfl) (axis i)
  rw [direct_acceleration hf,graph_derivative hf] at h
  exact h.symm

end Curvature.Registration.HitTangency
