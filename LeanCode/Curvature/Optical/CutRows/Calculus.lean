import Curvature.Optical.CutRestriction
import Curvature.Optical.CutSlots.Signed
import Curvature.Geometry.NormalFoliation.Evolution

/-!
# Scalar curvature commutators along a cut

For `st:closure-frame:cut` take constant coordinate directions. The
differentiated pairings involve only the scalar germs along the cut.
This is also the form of the calculation that is valid at a time cap.
-/

open Filter Set Module Manifold IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutRows

open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} {g : E → Form E} {z : E}

def D (g : E → Form E) (Y : E → E) (z : E) : Lin E E :=
  fderiv ℝ Y z + (christoffel g z).flip (Y z)

theorem D_apply (g : E → Form E) (Y : E → E) (z u : E) :
    D g Y z u = fderiv ℝ Y z u + christoffel g z u (Y z) := rfl

theorem D_const (g : E → Form E) (z u w : E) :
    D g (fun _ => w) z u = christoffel g z u w := by
  rw [D_apply,fderiv_const_apply,zero_apply,zero_add]

theorem D_smooth [CompleteSpace E] (hg : IsMetricOn g O)
    {Y : E → E} (hY : ContDiffOn ℝ ∞ Y O) : ContDiffOn ℝ ∞ (D g Y) O :=
  (hY.fderiv_of_isOpen hg.isOpen (by simp)).add
    (((flipOp (E := E) (F := E)).contDiff.comp_contDiffOn hg.smooth_christoffel).clm_apply hY)

theorem pair_deriv (hg : IsMetricOn g O) (hz : z ∈ O) {M N : E → E}
    (hM : ContDiffOn ℝ ∞ M O) (hN : ContDiffOn ℝ ∞ N O) (u : E) :
    fderiv ℝ (fun y => g y (M y) (N y)) z u =
      g z (D g M z u) (N z) + g z (M z) (D g N z u) :=
  hg.vector_compatible hz u
    ((hM.contDiffAt (hg.isOpen.mem_nhds hz)).differentiableAt (by simp))
    ((hN.contDiffAt (hg.isOpen.mem_nhds hz)).differentiableAt (by simp))

theorem pair_commutator [CompleteSpace E] (hg : IsMetricOn g O) (hz : z ∈ O)
    (x y : E) {M N : E → E} (hM : ContDiffOn ℝ ∞ M O) (hN : ContDiffOn ℝ ∞ N O) :
    curvatureValue g z x y (N z) (M z) =
      fderiv ℝ (fun a => g a (D g M a y) (N a)) z x -
      fderiv ℝ (fun a => g a (D g M a x) (N a)) z y -
      g z (D g M z y) (D g N z x) + g z (D g M z x) (D g N z y) := by
  have hc := (hg.smooth_christoffel.contDiffAt (hg.isOpen.mem_nhds hz)).differentiableAt
    (by simp)
  have he := curvatureOp_eq_commutator hc (differentiableAt_const x)
    (differentiableAt_const y) ((hM.contDiffAt (hg.isOpen.mem_nhds hz)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have hb : lieBracket ℝ (fun _ : E => x) (fun _ => y) = fun _ => 0 := by
    funext w
    simp [lieBracket_eq]
  have h₀ : vectorDeriv (christoffel g) (fun _ => 0) M z = 0 := by
    simp [vectorDeriv]
  rw [hb,h₀,sub_zero] at he
  have h (u : E) : vectorDeriv (christoffel g) (fun _ => u) M = fun a => D g M a u := rfl
  rw [h,h] at he
  have hd (u : E) : ContDiffOn ℝ ∞ (fun a => D g M a u) O :=
    (D_smooth hg hM).clm_apply contDiffOn_const
  rw [curvatureValue,he,map_sub,sub_apply,pair_deriv hg hz (hd y) hN,
    pair_deriv hg hz (hd x) hN]
  change g z (D g (fun a => D g M a y) z x) (N z) -
    g z (D g (fun a => D g M a x) z y) (N z) = _
  ring

theorem four_const [CompleteSpace E] (hg : IsMetricOn g O) (hz : z ∈ O) (x y w r : E) :
    curvatureValue g z x y w r =
      fderiv ℝ (fun a => g a (christoffel g a y r) w) z x -
      fderiv ℝ (fun a => g a (christoffel g a x r) w) z y -
      g z (christoffel g z y r) (christoffel g z x w) +
      g z (christoffel g z x r) (christoffel g z y w) := by
  simpa only [D_const] using pair_commutator hg hz x y (contDiffOn_const (c := r))
    (contDiffOn_const (c := w))

end Curvature.Optical.CutRows
