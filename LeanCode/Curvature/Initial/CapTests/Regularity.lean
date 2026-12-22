import Curvature.Initial.DiagonalCaps.Bounds
import Curvature.Initial.Cap.Outer.Calculus

/-!
# Continuity of the angular slots

For `st:fd084-2:pointwise`, extend the phase homogeneously in the
angular variable, with the origin removed. Two derivatives of the
metric and the given four derivatives of the phase suffice to
differentiate the normalized gradient and lapse in angle. All
continuity assertions concern the original pointwise functions.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff Topology Matrix.Norms.Frobenius Manifold Real
noncomputable section

namespace Curvature.Initial.CapTests
open Angular (Sphere Space planeAt)
open DiagonalCaps (Geometry)
open Coercivity (radial)
open Cap.Outer (Ω lift opened mem smooth_radial)

variable (G : Geometry)

theorem lift_phase : ContDiffOn ℝ 4 (lift G.u) Ω :=
  contMDiffOn_iff_contDiffOn.mp (G.smooth.comp_contMDiffOn
    (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((smooth_radial.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 4)).comp
        contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz)))

theorem lift_differential :
    ContDiffOn ℝ 2 (lift (fun z => fderiv ℝ (G.phase z.2).u z.1)) Ω := by
  let L := ContinuousLinearMap.inl ℝ Space Space
  have hd := (lift_phase G).fderiv_of_isOpen opened (by norm_num : (2:ℕ∞ω)+1 ≤ 4)
  refine (hd.clm_comp (contDiffOn_const (c := L))).congr fun z hz => ?_
  have h := ((lift_phase G).contDiffAt (opened.mem_nhds hz)).differentiableAt (by norm_num)
  exact (h.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv

theorem lift_gradient :
    ContDiffOn ℝ 2 (lift (fun z => G.metric.grad (G.phase z.2).u z.1)) Ω := by
  have hi : ContDiff ℝ 2 (fun x => (G.metric.dot x).inverse) :=
    contDiffOn_univ.mp G.metric.inverse_regular
  exact (hi.comp_contDiffOn contDiffOn_fst).clm_apply (lift_differential G)

theorem lift_lapse : ContDiffOn ℝ 2 (lift (fun z => G.a z.2 z.1)) Ω := by
  have hg : ContDiff ℝ 2 G.metric.dot := contDiffOn_univ.mp G.metric.dot_regular
  let V := lift (fun z => G.metric.grad (G.phase z.2).u z.1)
  have hp (z : Space × Space) : 0 < G.metric.dot z.1 (V z) (V z) :=
    G.metric.pos (mem_univ _) ((G.phase (radial z.2)).nonzero z.1 (mem_univ _))
  have hh := ((hg.comp_contDiffOn contDiffOn_fst).clm_apply (lift_gradient G)).clm_apply
    (lift_gradient G)
  exact (hh.sqrt fun z _ => (hp z).ne').inv fun z _ => (Real.sqrt_pos.mpr (hp z)).ne'

theorem lift_normal : ContDiffOn ℝ 2 (lift (fun z => G.N z.2 z.1)) Ω :=
  (lift_lapse G).smul (lift_gradient G)

theorem angular_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space × Sphere → E} (hf : ContDiffOn ℝ 2 (lift f) Ω)
    (w : Sphere) (e : planeAt w) :
    Continuous (fun x => AngularChain.d (fun z => f (x,z)) w e) := by
  have hd := hf.continuousOn_fderiv_of_isOpen opened (by norm_num)
  have he := (hd.clm_apply (continuousOn_const (c := ((0:Space),e.val)))).comp_continuous
    (continuous_id.prodMk continuous_const) (fun x => mem x w)
  refine he.congr fun x => ?_
  have hh := (hf.contDiffAt (opened.mem_nhds (mem x w))).differentiableAt (by norm_num)
  exact DFunLike.congr_fun
    (hh.hasFDerivAt.comp w.val (hasFDerivAt_prodMk_right (𝕜 := ℝ) x w.val)).fderiv.symm e.val

theorem da_continuous (w : Sphere) : Continuous (G.daLength w) := by
  exact (continuous_finsetSum _ fun i _ =>
    (angular_continuous (lift_lapse G) w (CapArea.frame w i)).pow 2).sqrt

theorem dN_continuous (w : Sphere) : Continuous (G.dNLength w) := by
  have hg : Continuous G.metric.dot := continuousOn_univ.mp G.metric.dot_regular.continuousOn
  apply Continuous.sqrt
  refine continuous_finsetSum _ fun i _ => ?_
  have hi := angular_continuous (lift_normal G) w (CapArea.frame w i)
  exact (((hg.clm_apply hi).clm_apply hi).sqrt).pow 2

end Curvature.Initial.CapTests
