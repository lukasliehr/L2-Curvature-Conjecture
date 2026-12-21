import Curvature.Graph.ExactH.Basic
import Curvature.Geometry.HarmonicBackground.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Dependence of the maximal graph equation on its lower jets

For Lemma 28.12 cancel the strictly positive normalizing factor.
With the Hessian fixed, compare the two remaining expressions in
one common Lipschitz neighbourhood of the contact jet.

See `sc:graph:tangency`.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Graph.Tangency

open Sobolev (axis)
open RicciCoordinates (Mat)
variable {G : MetricField} {O : Set Einstein.X} {Ω : Set X} {f g : X → ℝ} {x : X}

abbrev Variables := X × ℝ × Slope × Hess

def point (z : Variables) : Einstein.X := Einstein.point z.2.1 z.1

def A (G : MetricField) (z : Variables) := (directH G z.1 z.2.1 z.2.2.1)⁻¹

def lower (G : MetricField) (z : Variables) (i j : Fin 3) :=
  conormal z.2.2.1 (Chart.christoffel G (point z) (directE z.2.2.1 i) (directE z.2.2.1 j))

def Q (G : MetricField) (z : Variables) : ℝ :=
  ∑ i, ∑ j, A G z i j * (z.2.2.2 (axis i) (axis j) + lower G z i j)

def jet (f g : X → ℝ) (x : X) : Variables :=
  (x,f x,fderiv ℝ f x,fderiv ℝ (fderiv ℝ g) x)

theorem equation : directEquation G f x ↔ Q G (jet f f x) = 0 := Iff.rfl

theorem point_smooth : ContDiff ℝ ∞ point :=
  Einstein.spacetime.contDiff.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst)

theorem direction_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun z : Variables => directE z.2.2.1 i) :=
  Einstein.spacetime.contDiff.comp (by
    exact (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).clm_apply
      contDiff_const).prodMk contDiff_const)

private def matrix : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

variable {z : Variables}

theorem A_smooth (hG : Chart.IsMetricOn G O) (hz : point z ∈ O)
    (hp : (directH G z.1 z.2.1 z.2.2.1).PosDef) :
    ContDiffAt ℝ ∞ (A G) z := by
  have hc := (hG.smooth.contDiffAt (hG.isOpen.mem_nhds hz)).comp z point_smooth.contDiffAt
  have hm : ContDiffAt ℝ ∞ (fun v : Variables => directH G v.1 v.2.1 v.2.2.1) z := by
    refine matrix.contDiff.contDiffAt.comp z
      (f := fun v : Variables => fun i j =>
        G (point v) (directE v.2.2.1 i) (directE v.2.2.1 j)) ?_
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (hc.clm_apply (direction_smooth i).contDiffAt).clm_apply (direction_smooth j).contDiffAt
  exact (HarmonicBackground.inverse_frobenius hp.det_pos.ne').1.comp z hm

theorem lower_smooth (hG : Chart.IsMetricOn G O) (hz : point z ∈ O) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun v => lower G v i j) z := by
  have hc := (hG.smooth_christoffel.contDiffAt (hG.isOpen.mem_nhds hz)).comp z
    point_smooth.contDiffAt
  have hd := (hc.clm_apply (direction_smooth i).contDiffAt).clm_apply
    (direction_smooth j).contDiffAt
  have ht := Einstein.spacetime.symm.contDiff.contDiffAt.comp z hd
  have hp : ContDiffAt ℝ ∞ (fun v : Variables => v.2.2.1) z := by fun_prop
  exact ht.fst.sub (hp.clm_apply ht.snd)

theorem Q_smooth (hG : Chart.IsMetricOn G O) (hz : point z ∈ O)
    (hp : (directH G z.1 z.2.1 z.2.2.1).PosDef) : ContDiffAt ℝ ∞ (Q G) z := by
  have hm := A_smooth hG hz hp
  have hh : ContDiffAt ℝ ∞ (fun v : Variables => v.2.2.2) z := by fun_prop
  unfold Q
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact ((RicciCoordinates.coord i j).contDiff.contDiffAt.comp z hm).mul
    (((hh.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add (lower_smooth hG hz i j))

theorem jet_continuous (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) :
    ContinuousOn (jet f g) Ω :=
  continuousOn_id.prodMk (hf.continuousOn.prodMk
    ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).prodMk
      ((hg.fderiv_of_isOpen ho (m := ∞) (by simp)).continuousOn_fderiv_of_isOpen ho (by simp))))

end Curvature.Graph.Tangency
