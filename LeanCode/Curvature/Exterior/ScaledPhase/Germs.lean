import Curvature.Exterior.ScaledPhase.Coefficients

/-!
# Spatial differentiation at a time face

For `st:fd094-2:scaled-phase`, first differentiate the smooth open
representative, then restrict to the closed slab. At fixed time the
two representatives agree on a full spatial neighbourhood, even at
either endpoint of the interval.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.ScaledPhase

open Angular (Space)
open Optical.Slab (Germ side germ_iff)
open Optical.NormalData (column)

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I : Set ℝ} {f : ℝ × E → F} {g : ℝ × E → G} {z : ℝ × E}

theorem germ_pair (hf : Germ I f z) (hg : Germ I g z) :
    Germ I (fun x => (f x,g x)) z := by
  obtain ⟨U,u,ho,hz,hu,he⟩ := hf
  obtain ⟨V,v,hv,hz',hw,he'⟩ := hg
  exact ⟨U ∩ V,fun x => (u x,v x),ho.inter hv,⟨hz,hz'⟩,
    (hu.mono inter_subset_left).prodMk (hw.mono inter_subset_right),
    (he.and he').mono fun _ h => Prod.ext h.1 h.2⟩

theorem germ_spatial {s : ℝ} {x : E} (hs : s ∈ I) (hf : Germ I f (s,x)) :
    ContDiffAt ℝ ∞ (fun y => f (s,y)) x := by
  obtain ⟨U,u,ho,hx,hu,he⟩ := hf.open_extension
  have h : ContDiffAt ℝ ∞ (fun y : E => (s,y)) x := contDiffAt_const.prodMk contDiffAt_id
  refine ((hu.contDiffAt (ho.mem_nhds hx)).comp x h).congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt (ho.mem_nhds hx)] with y hy
  exact (he ⟨⟨hs,mem_univ _⟩,hy⟩).symm

theorem germ_gradient {φ : ℝ × Space × E → ℝ} {x : ℝ × Space × E}
    (hφ : Germ I φ x) :
    Germ I (fun z : ℝ × Space × E =>
      _root_.gradient (fun y => φ (z.1,y,z.2.2)) z.2.1) x := by
  obtain ⟨U,u,ho,hx,hu,he⟩ := hφ.open_extension
  let L := (ContinuousLinearMap.inr ℝ ℝ (Space × E)).comp (ContinuousLinearMap.inl ℝ Space E)
  refine germ_iff.mpr ⟨U,fun z => column ((fderiv ℝ u z).comp L),ho,hx,?_,?_⟩
  · have hd := hu.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))
    exact (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp_contDiffOn
      (hd.clm_comp contDiffOn_const)
  intro z hz
  let a := fun y : Space => (z.1,y,z.2.2)
  have ha : HasFDerivAt a L z.2.1 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).comp z.2.1
      (hasFDerivAt_prodMk_left z.2.1 z.2.2)
  have h : u ∘ a =ᶠ[𝓝 z.2.1] φ ∘ a := by
    filter_upwards [ha.continuousAt (ho.mem_nhds hz.2)] with y hy
    exact he ⟨⟨hz.1.1,mem_univ _⟩,hy⟩
  have hd := ((hu.contDiffAt (ho.mem_nhds hz.2)).differentiableAt (by simp)).hasFDerivAt
  change column ((fderiv ℝ u z).comp L) = column (fderiv ℝ (φ ∘ a) z.2.1)
  rw [← h.fderiv_eq,(hd.comp z.2.1 ha).fderiv]

end Curvature.Exterior.ScaledPhase
