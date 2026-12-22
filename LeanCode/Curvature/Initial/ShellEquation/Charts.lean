import Curvature.Initial.ShellAngular.Basic
import Curvature.Initial.OverlapSpatial.Graph

/-!
# Smooth graph coefficients on the full rotation chart

For `st:a19-angular-cap:collar`, the identity to be differentiated
holds on an open neighbourhood of every point of the closed
cylinder. Only positive definiteness is needed for the smoothness
of the principal and lower terms on this larger set.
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

open OverlapCoefficients (state State pack positionL slopeL state_mem)
open Continuity.Parameters (rotated_smooth)

def Ω := strip (Ioo (-2:ℝ) 2)
def Λ := ball (0:Plane) 1

theorem opened : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
theorem open_chart : IsOpen Λ := isOpen_ball

private theorem gradient_rotation (i : Index) (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (fun z : Plane × Ambient => fderiv ℝ (rotate (Q i z.1) g) z.2)
      (Λ ×ˢ univ) := by
  have hh := rotated_smooth (RotationCharts.Q_smooth i) hg
  have ho : IsOpen (Λ ×ˢ (univ : Set Ambient)) := open_chart.prod isOpen_univ
  let L := ContinuousLinearMap.inr ℝ Plane Ambient
  have hd := (hh.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_comp
    (contDiffOn_const (c := L))
  refine hd.congr ?_
  intro z hz
  have he := (hh.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  exact (he.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv

private theorem smooth_state (i : Index) (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    ContDiffOn ℝ ∞ (fun z : Domain => state (rotate (Q i z.2) g)
      (rotate (Q i z.2) k) z.1) (univ ×ˢ Λ) := by
  let L := fun z : Domain => (z.2,positionL z.1)
  have hc : ContDiffOn ℝ ∞ L (univ ×ˢ Λ) :=
    contDiffOn_snd.prodMk (positionL.contDiff.comp_contDiffOn contDiffOn_fst)
  have hm : MapsTo L (univ ×ˢ Λ) (Λ ×ˢ univ) := fun _ hz => ⟨hz.2,trivial⟩
  have h₁ := (rotated_smooth (RotationCharts.Q_smooth i) hg).comp hc hm
  have h₂ := (rotated_smooth (RotationCharts.Q_smooth i) hk).comp hc hm
  have hh := (gradient_rotation i hg).comp hc hm
  exact h₁.prodMk (hh.prodMk (h₂.prodMk (slopeL.contDiff.comp_contDiffOn contDiffOn_fst)))

variable (U : Uniform η d CL CG g k) (i : Index)
include U

theorem smooth_chartA : ContDiffOn ℝ ∞ (chartA g i) (univ ×ˢ ball (0:Plane) 1) := by
  have hh := pack.contDiff.comp_contDiffOn (smooth_state i U.local_data.metric U.local_data.tensor)
  refine (OverlapCoefficients.smooth_aMap.comp hh (fun z hz => state_mem
    (Local.rotate_positive (RotationCharts.Q_spec i hz.2).1 U.local_data.positive) _ z.1)).congr ?_
  exact fun z hz => (OverlapCoefficients.aMap_state
    (Local.rotate_positive (RotationCharts.Q_spec i hz.2).1 U.local_data.positive) _ z.1).symm

theorem smooth_chartF : ContDiffOn ℝ ∞ (chartF g k i) (univ ×ˢ ball (0:Plane) 1) := by
  have hh := pack.contDiff.comp_contDiffOn (smooth_state i U.local_data.metric U.local_data.tensor)
  refine (OverlapCoefficients.smooth_fMap.comp hh (fun z hz => state_mem
    (Local.rotate_positive (RotationCharts.Q_spec i hz.2).1 U.local_data.positive) _ z.1)).congr ?_
  exact fun z hz => (OverlapCoefficients.fMap_state
    (Local.rotate_smooth _ U.local_data.metric)
    (Local.rotate_positive (RotationCharts.Q_spec i hz.2).1 U.local_data.positive)
    (Local.rotate_symm U.local_data.symm _) z.1).symm

end Curvature.Initial.ShellEquation
