import Curvature.Initial.ShellEquation.Linearize

/-!
# The angular family solves the nonlinear PDE on the open strip

Identify the ordered derivatives in the interior estimates with
the graph equation derivatives on every parameter slice. No
extension of the equation outside the actual maximal interval is
assumed in taking parameter derivatives.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellEquation
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip)
open Parabolic.Interior (Event D dt)
open Parabolic.Interior.Mixed (MatrixField principal drift)
open Local.Rotation (Index)
open Local (rotate)
open RotationCharts (Q)
open Strip (Uniform)
open Sobolev (axis directional)
open ShellAngular (family r v)
open OverlapCoefficients (Domain chartA chartF)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {η d CL CG : ℝ} {g k : Field} {i : Index} {l : Plane} {x : Event}

open Parabolic.Graph (spatial hessian)
open Parabolic.Continuation (remainder remainderRhs domain)
open Parabolic.Interior.Mixed (jet)
open ShellComposition (P)

private theorem partial_eq {u : Event → ℝ} (h : ContDiffOn ℝ ∞ u Ω) (hx : x ∈ Ω) (a : Fin 2) :
    spatial a u x = jet [some a] u x := by
  have hd := (h.contDiffAt (opened.mem_nhds hx)).differentiableAt (by simp)
  exact ((hd.hasFDerivAt.comp x.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2)).hasLineDerivAt (axis a)).lineDeriv

private theorem gradient_eq {u : Event → ℝ} (h : ContDiffOn ℝ ∞ u Ω) (hx : x ∈ Ω) :
    D u x = slope u x :=
  PiLp.ext fun a => (Parabolic.Interior.Mixed.first_eq opened h hx a).trans
    (partial_eq h hx a).symm

private theorem hessian_eq {u : Event → ℝ} (h : ContDiffOn ℝ ∞ u Ω) (hx : x ∈ Ω)
    (a b : Fin 2) : D (D u) x a b = hessian u x a b := by
  have hs : ContDiffOn ℝ ∞ (spatial b u) Ω :=
    (Parabolic.Graph.spatial_regular_step isOpen_Ioo h b).1
  have he : jet [some b] u =ᶠ[𝓝 x] spatial b u :=
    (opened.eventually_mem hx).mono fun _ hz => (partial_eq h hz b).symm
  rw [Parabolic.Interior.Mixed.second_eq opened h hx]
  exact (DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (0,axis a)).trans
    (partial_eq hs hx a).symm

private theorem actual {T : WithTop ℝ} (u : Continuity.Incoming g k T)
    (ht : ((2:ℝ):WithTop ℝ) < T) {f : Event → ℝ} (hf : f = remainder u.solution.f)
    (hs : ContDiffOn ℝ ∞ f Ω) (hx : x ∈ Ω) : dt f x = remainderRhs g k f x := by
  have hm : domain (-2) T ∈ 𝓝 x.1 := by
    refine mem_of_superset (isOpen_Ioo.mem_nhds hx.1) ?_
    exact fun _ h => ⟨h.1.le,(WithTop.coe_lt_coe.mpr h.2).trans ht⟩
  have hd := ((hs.contDiffAt (opened.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hi : HasDerivAt (fun t => f (t,x.2)) (dt f x) x.1 :=
    hd.comp_hasDerivAt x.1 ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  subst f
  have hu := (Parabolic.Continuation.graph_equation_iff u.solution.regular).mp
    u.solution.equation x.1 (mem_of_mem_nhds hm) x.2
  exact hi.unique (hu.hasDerivAt hm)

theorem equation (U : Uniform η d CL CG g k) (i : Index)
    (hl : l ∈ Λ) (hx : x ∈ Ω) :
    dt (base U i l) x = P g k i l (base U i l) [] x := by
  have h := (smooth_base U i).event hl
  have hd := RotationCharts.Q_spec i hl
  have he := ShellAngular.r_eq U i hl
  let ht := U.member (Q i l) hd.1
  rw [actual ht.graph ht.later (f := base U i l) he h hx]
  simp only [P,ShellComposition.A,ShellComposition.F,List.map_nil,directional,
    ShellComposition.argument,gradient_eq h hx,hessian_eq h hx]
  rfl

end Curvature.Initial.ShellEquation
