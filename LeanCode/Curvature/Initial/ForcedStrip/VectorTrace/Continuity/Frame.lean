import Curvature.Initial.ForcedStrip.VectorTrace.Basic
import Curvature.Initial.RotationCharts.Basic
import Curvature.Alignment.MatrixRoots

/-!
# Smooth graph frames on the closed strip

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). At each cap
the horizontal differential is the restriction of the within derivative
of the full graph. The matrix inverse square root is evaluated only on
positive definite matrices.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label)
open RicciCoordinates (field form Mat coord)
open Sobolev (axis)
open Continuity (box times)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {P : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum P CL ε g k F)

theorem smooth_push_box (F : Phase) (w : Sphere) :
    ContDiffOn ℝ ∞ (fun z : Label => F.push w z.1 z.2) (box 2) := by
  have hd := (F.smooth_X w).fderivWithin (Continuity.box_unique (by norm_num : (-2:ℝ) < 2))
    (m := ∞) (by simp)
  refine (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ Plane))).congr ?_
  rintro ⟨s,y⟩ hz
  have hr := hasFDerivAt_prodMk_right (𝕜 := ℝ) s y
  have hu := ((F.smooth_X w).differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have hm : ∀ᶠ z in 𝓝 y, (s,z) ∈ box 2 := .of_forall fun _ => ⟨hz.1,trivial⟩
  exact (hu.comp_hasFDerivAt y hr hm).fderiv

include H

theorem smooth_gamma_box (w : Sphere) :
    ContDiffOn ℝ ∞ (fun z : Label => F.gamma g w z.1 z.2) (box 2) := by
  have hp := smooth_push_box F w
  have hg := ((H.ambient.joint_form F).restrict w).smooth.comp (F.smooth_X w)
    (fun z hz => F.mem w hz)
  have he (i j : Fin 2) : ContDiffOn ℝ ∞ (fun z : Label => F.gamma g w z.1 z.2 i j)
      (box 2) := by
    refine ((hg.clm_apply (hp.clm_apply (contDiffOn_const (c := axis i)))).clm_apply
      (hp.clm_apply (contDiffOn_const (c := axis j)))).congr ?_
    intro z hz
    exact (RicciCoordinates.form_axis _ i j).symm.trans (F.push_pair w g hz.1 z.2 _ _).symm
  exact (RotationCharts.matrixOf 2).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => he i j)

omit H in
theorem orthogonalizer_smooth {A : Label → Mat 2} (hA : ContDiffOn ℝ ∞ A (box 2))
    (hp : ∀ z ∈ box 2, (A z).PosDef) :
    ContDiffOn ℝ ∞ (fun z => Phase.orthogonalizer (A z)) (box 2) :=
  (Alignment.MatrixRoots.field_smooth hA hp).2

omit H in
theorem matrix_vector_smooth {A : Label → Mat 2} (hA : ContDiffOn ℝ ∞ A (box 2))
    (v : Plane) :
    ContDiffOn ℝ ∞ (fun z => euclideanOperator (A z) v) (box 2) := by
  apply (contDiffOn_piLp 2).mpr
  intro j
  change ContDiffOn ℝ ∞ (fun z => ∑ l, A z j l * v l) (box 2)
  exact ContDiffOn.sum fun l _ =>
    ((coord j l).contDiff.comp_contDiffOn hA).mul contDiffOn_const

theorem smooth_leafFrame (w : Sphere) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => F.leafFrame g w x i) (F.S w) := by
  have hp (z : Label) (_hz : z ∈ box 2) : (F.gamma g w z.1 z.2).PosDef :=
    EntireGraph.induced_pos (F.orthogonal w) H.ambient.data.positive
      (fun a => F.f w (z.1,a)) z.2
  have hr := orthogonalizer_smooth (smooth_gamma_box H w) hp
  have h := (smooth_push_box F w).clm_apply (matrix_vector_smooth hr (axis i))
  refine (h.comp (H.inverse.smooth_labels w) (fun _ hx => F.labels_mem w hx)).congr ?_
  intro x hx
  rfl

end Curvature.Initial.ForcedStrip.VectorTrace
