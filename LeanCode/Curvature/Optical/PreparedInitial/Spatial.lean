import Curvature.Optical.PreparedInitial.Basic

/-!
# Continuity of the spatial derivatives on the angular product

Proposition 29.19 (`sc:optical:prepared-initial`). Differentiate
the full coordinate expression in an angular chart, then restrict
its derivative to the fixed horizontal factor. This procedure can
be repeated with an operator-valued target for the Hessian.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PreparedInitial

open Angular (Sphere Space ChartPlane)

local notation "M" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

theorem spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Space × Sphere → E} (hu : ContMDiff M 𝓘(ℝ,E) ∞ u) :
    ContMDiff M 𝓘(ℝ,Space →L[ℝ] E) ∞
      (fun z : Space × Sphere => fderiv ℝ (fun x => u (x,z.2)) z.1) := by
  intro z
  let e := chartAt ChartPlane z.2
  have hz : z.2 ∈ e.source := mem_chart_source ChartPlane z.2
  have hc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source := contMDiffOn_chart
  have hc' : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target := contMDiffOn_chart_symm
  let p : Space × Sphere → Space × ChartPlane := fun w => (w.1,e w.2)
  let v : Space × ChartPlane → E := fun w => u (w.1,e.symm w.2)
  have hp : ContMDiffAt M 𝓘(ℝ,Space × ChartPlane) ∞ p z :=
    contMDiffAt_fst.prodMk_space
      ((hc.contMDiffAt (e.open_source.mem_nhds hz)).comp z contMDiffAt_snd)
  have hv (w : Space × Sphere) (hw : w.2 ∈ e.source) : ContDiffAt ℝ ∞ v (p w) := by
    have hh : ContMDiffAt 𝓘(ℝ,Space × ChartPlane) M ∞
        (fun a : Space × ChartPlane => (a.1,e.symm a.2)) (p w) :=
      contDiffAt_fst.contMDiffAt.prodMk
        ((hc'.contMDiffAt (e.open_target.mem_nhds (e.map_source hw))).comp
          (p w) contDiffAt_snd.contMDiffAt)
    exact ((hu _).comp (p w) hh).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun w => (fderiv ℝ v w).comp
      (ContinuousLinearMap.inl ℝ Space ChartPlane)) (p z) :=
    ((hv z hz).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_comp contDiffAt_const
  refine (hd.contMDiffAt.comp z hp).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz)]
    with w hw
  have hs : v ∘ (fun x => (x,e w.2)) = (fun x => u (x,w.2)) := by
    funext x
    simp only [Function.comp_apply,v,e.left_inv (show w.2 ∈ e.source from hw)]
  rw [← hs]
  exact ((hv w hw).differentiableAt (by simp)).hasFDerivAt.comp w.1
    (hasFDerivAt_prodMk_left w.1 (e w.2)) |>.fderiv

theorem continuous_Dx {u : Space × Sphere → ℝ} (hu : ContMDiff M 𝓘(ℝ,ℝ) ∞ u) :
    Continuous (fun z : Space × Sphere => Dx u z.2 z.1) :=
  (spatial hu).continuous

theorem continuous_Dxx {u : Space × Sphere → ℝ} (hu : ContMDiff M 𝓘(ℝ,ℝ) ∞ u) :
    Continuous (fun z : Space × Sphere => Dxx u z.2 z.1) :=
  (spatial (spatial hu)).continuous

end Curvature.Optical.PreparedInitial
