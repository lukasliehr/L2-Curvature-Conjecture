import Curvature.Restart.WeightedExterior.Evolution

/-!
# Commuting a label derivative with time through the initial face

The local extensions in `st:fd204-2:weighted-transport` need not
agree away from the spacetime slab. The ambient derivatives agree
with the actual spatial derivatives and right time derivatives on
the slab, so the ordinary mixed derivative theorem applies.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Joint

variable {R t b : ℝ} {x : X} {J : Set ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → X → E} {U : Set (ℝ × X)} {A : ℝ × X → E}

theorem continuous (h : Joint J R f) :
    ContinuousOn (Function.uncurry f) (J ×ˢ (exterior R : Set X)) := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  obtain ⟨G,W,ho,hm,hs,he⟩ := h t ht x hx
  refine (hs.continuousOn.continuousAt (ho.mem_nhds hm)).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm),self_mem_nhdsWithin]
      with z hz hz' using (he ⟨hz,hz'⟩).symm
  · exact (he ⟨hm,ht,hx⟩).symm

theorem coord {g : ℝ → X → Mat} (hg : Joint J R g) (i j : Idx) :
    Joint J R (fun t x => g t x i j) := by
  intro t ht x hx
  obtain ⟨G,W,ho,hm,hs,he⟩ := hg t ht x hx
  refine ⟨(RicciCoordinates.coord i j) ∘ G,W,ho,hm,
    (RicciCoordinates.coord i j).contDiff.comp_contDiffOn hs,?_⟩
  intro z hz
  exact congrArg (RicciCoordinates.coord i j) (he hz)

private theorem localSpace (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ A U)
    (he : EqOn A (Function.uncurry f) (U ∩ J ×ˢ (exterior R : Set X)))
    (i : Idx) : EqOn (fun z => fderiv ℝ A z (0,axis i))
      (Function.uncurry (fun t => part i (f t))) (U ∩ J ×ˢ (exterior R : Set X)) := by
  rintro ⟨t,x⟩ ⟨hz,ht,hx⟩
  have hh : f t =ᶠ[𝓝 x] fun y => A (t,y) := by
    have hc : ContinuousAt (fun y : X => (t,y)) x := by fun_prop
    filter_upwards [hc.eventually (ho.eventually_mem hz),(exterior R).isOpen.eventually_mem hx]
      with y hy hy' using (he (show (t,y) ∈ _ from ⟨hy,ht,hy'⟩)).symm
  have hd := ((hs.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  change fderiv ℝ A (t,x) (0,axis i) = fderiv ℝ (f t) x (axis i)
  rw [hh.fderiv_eq (𝕜 := ℝ)]
  exact (DFunLike.congr_fun hd.fderiv (axis i)).symm

theorem spatial (h : Joint J R f) (i : Idx) : Joint J R (fun t => part i (f t)) := by
  intro t ht x hx
  obtain ⟨G,W,ho,hm,hs,he⟩ := h t ht x hx
  exact ⟨_,W,ho,hm,(hs.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const,
    localSpace ho hs he i⟩

private theorem localTime (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ A U)
    (he : EqOn A (Function.uncurry f) (U ∩ Ico 0 b ×ˢ (exterior R : Set X)))
    (hm : (t,x) ∈ U) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R) :
    HasDerivWithinAt (fun s => f s x) (fderiv ℝ A (t,x) (1,0)) (Ici 0) t := by
  have hd := ((hs.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have ha := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  refine ha.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht.1
  have hc : ContinuousAt (fun s : ℝ => (s,x)) t := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc (ho.mem_nhds hm)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2),self_mem_nhdsWithin] with s hs' hb h0
  exact (he (show (s,x) ∈ _ from ⟨hs',⟨h0,hb⟩,hx⟩)).symm

private theorem timeEq (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ A U)
    (he : EqOn A (Function.uncurry f) (U ∩ Ico 0 b ×ˢ (exterior R : Set X))) :
    EqOn (fun z => fderiv ℝ A z (1,0))
      (Function.uncurry (fun s y => derivWithin (fun r => f r y) (Ici 0) s))
      (U ∩ Ico 0 b ×ˢ (exterior R : Set X)) := by
  rintro ⟨s,y⟩ ⟨hz,ht,hx⟩
  exact ((localTime ho hs he hz ht hx).derivWithin (uniqueDiffOn_Ici _ _ ht.1)).symm

theorem time (h : Joint (Ico 0 b) R f) :
    Joint (Ico 0 b) R (fun s y => derivWithin (fun r => f r y) (Ici 0) s) := by
  intro t ht x hx
  obtain ⟨G,W,ho,hm,hs,he⟩ := h t ht x hx
  exact ⟨_,W,ho,hm,(hs.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const,
    timeEq ho hs he⟩

theorem has_time (h : Joint (Ico 0 b) R f) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R) :
    HasDerivWithinAt (fun s => f s x) (derivWithin (fun s => f s x) (Ici 0) t) (Ici 0) t := by
  obtain ⟨G,W,ho,hm,hs,he⟩ := h t ht x hx
  exact (localTime ho hs he hm ht hx).differentiableWithinAt.hasDerivWithinAt

theorem comm (h : Joint (Ico 0 b) R f) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R) (i : Idx) :
    derivWithin (fun s => part i (f s) x) (Ici 0) t =
      part i (fun y => derivWithin (fun s => f s y) (Ici 0) t) x := by
  obtain ⟨G,W,ho,hm,hs,he⟩ := h t ht x hx
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ G) W := hs.fderiv_of_isOpen ho (by simp)
  have hl := timeEq ho (hd.clm_apply contDiffOn_const) (localSpace ho hs he i)
    (show (t,x) ∈ _ from ⟨hm,ht,hx⟩)
  have hr := localSpace ho (hd.clm_apply contDiffOn_const) (timeEq ho hs he) i
    (show (t,x) ∈ _ from ⟨hm,ht,hx⟩)
  have hc : ContDiffAt ℝ 2 G (t,x) := (hs.contDiffAt (ho.mem_nhds hm)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  obtain ⟨ha,hb⟩ := GeometryBackground.mixed_second hc (1,0) (0,axis i)
  exact hl.symm.trans (ha.trans (hb.trans ((GeometryBackground.mixed_second hc (0,axis i)
    (1,0)).1.symm.trans hr)))

end Joint
end Curvature.Restart.Exterior
