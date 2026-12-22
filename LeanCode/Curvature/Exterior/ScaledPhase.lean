import Curvature.Exterior.ScaledPhase.Scaling
import Curvature.Exterior.ScaledPhase.Symbols

/-!
# Angular regularity of the scaled phase

For `st:fd094-2:scaled-phase` the rescaling leaves the angular
coordinate fixed. The same open representative of the phase supplies
the ambient derivatives for the momentum, through both time faces.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology Curvature.Optical.Slab
noncomputable section

namespace Curvature.Exterior.ScaledPhase

open Angular (Sphere Space ChartPlane)
open Optical.Slab (side Germ Smooth)
open Optical.NormalData (Model)

set_option synthInstance.maxSize 3072

local notation "A" => maximalAtlas (𝓡 2) ∞ Sphere
local notation "T" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {Λ R R₀ S s : ℝ} (d : ScaledPhase Λ R R₀ S)
    {e : OpenPartialHomeomorph Sphere ChartPlane} {w : Sphere}

theorem ψ_germ (hs : s ∈ d.J) (Y : Space) (he : e ∈ A) (hw : w ∈ e.source) :
    Germ d.J (fun z : ℝ × Model => d.ψ z.1 z.2.1 (e.symm z.2.2)) (s,Y,e w) := by
  let b := fun z : ℝ × Model => (R*z.1,R • z.2.1,z.2.2)
  have hc : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have hm : MapsTo b (side d.J Model) (side (Icc 0 S) Model) :=
    fun _ hz => ⟨d.scaled_time hz.1,mem_univ _⟩
  have hf : Germ (Icc 0 S) (fun z : ℝ × Model => d.u (z.1,z.2.1,e.symm z.2.2))
      (b (s,Y,e w)) :=
    Optical.Slab.product_iff.mp d.smooth_u _ (chart_mem_maximalAtlas (R • Y))
      e he _ (d.scaled_time hs) (R • Y) (mem_chart_source _ _) w hw
  exact (reindex (x := (s,Y,e w)) hc hm hf).postcomp (a := fun y : ℝ => R⁻¹*y)
    ⟨hs,mem_univ _⟩ isOpen_univ (mem_univ _) (contDiff_const.mul contDiff_id).contDiffOn

theorem p_germ (hs : s ∈ d.J) (Y : Space) (he : e ∈ A) (hw : w ∈ e.source) :
    Germ d.J (fun z : ℝ × Model => d.p z.1 z.2.1 (e.symm z.2.2)) (s,Y,e w) :=
  germ_gradient (d.ψ_germ hs Y he hw)

theorem ψ_fixed (w : Sphere) : Smooth d.J (fun z : ℝ × Space => d.ψ z.1 z.2 w) := by
  rintro ⟨s,Y⟩ ⟨hs,-⟩
  let c := chartAt ChartPlane w
  have hw : w ∈ c.source := mem_chart_source _ _
  have hg := d.ψ_germ hs Y (chart_mem_maximalAtlas w) hw
  let b := fun z : ℝ × Space => (z.1,z.2,c w)
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have h := reindex (x := (s,Y)) hb (I := d.J) (J := d.J)
    (fun _ hz => ⟨hz.1,mem_univ _⟩) hg
  change Germ d.J (fun z : ℝ × Space => d.ψ z.1 z.2 (c.symm (c w))) (s,Y) at h
  rwa [c.left_inv hw] at h

/-- Smoothness on the actual product with the angular sphere. -/
theorem angular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Space × Sphere → E}
    (h : ∀ t ∈ d.J, ∀ (Y : Space) (w : Sphere),
      let c := chartAt ChartPlane w
      Germ d.J (fun z : ℝ × Model => f (z.1,z.2.1,c.symm z.2.2)) (t,Y,c w)) :
    ContMDiffOn T 𝓘(ℝ,E) ∞ f (d.J ×ˢ univ) := by
  rintro ⟨t,Y,w⟩ hz
  let c := chartAt ChartPlane w
  let a := fun p : ℝ × Space × Sphere => (p.1,p.2.1,c p.2.2)
  have hw : w ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c c.source := contMDiffOn_chart
  have hid : ContMDiffAt T T ∞ (id : ℝ × Space × Sphere → ℝ × Space × Sphere) (t,Y,w) :=
    contMDiffAt_id
  have ha : ContMDiffAt T 𝓘(ℝ,ℝ × Model) ∞ a (t,Y,w) :=
    hid.fst.prodMk_space (hid.snd.fst.prodMk_space
      ((hc.contMDiffAt (c.open_source.mem_nhds hw)).comp _ hid.snd.snd))
  have hg := (h t hz.1 Y w).regular ⟨hz.1,mem_univ _⟩
  have hm : MapsTo a (d.J ×ˢ univ) (side d.J Model) :=
    fun _ hp => ⟨hp.1,mem_univ _⟩
  refine (hg.contMDiffWithinAt.comp (t,Y,w) ha.contMDiffWithinAt hm).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hid.snd.snd.continuousAt (c.open_source.mem_nhds hw))] with p hp
  change f p = f (p.1,p.2.1,c.symm (c p.2.2))
  rw [c.left_inv (show p.2.2 ∈ c.source from hp)]

theorem smooth_ψ :
    ContMDiffOn T 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × Space × Sphere => d.ψ z.1 z.2.1 z.2.2)
      (d.J ×ˢ univ) :=
  d.angular fun _ hs Y w =>
    d.ψ_germ hs Y (chart_mem_maximalAtlas w) (mem_chart_source _ _)

theorem smooth_p :
    ContMDiffOn T 𝓘(ℝ,Space) ∞ (fun z : ℝ × Space × Sphere => d.p z.1 z.2.1 z.2.2)
      (d.J ×ˢ univ) :=
  d.angular fun _ hs Y w =>
    d.p_germ hs Y (chart_mem_maximalAtlas w) (mem_chart_source _ _)

theorem smooth_q :
    ContMDiffOn T 𝓘(ℝ,Space) ∞ (fun z : ℝ × Space × Sphere => d.q z.1 z.2.1 z.2.2)
      (d.J ×ˢ univ) :=
  d.smooth_p.sub ((contMDiff_coe_sphere (n := 2)).comp
    (contMDiff_snd.comp contMDiff_snd)).contMDiffOn

end Curvature.Exterior.ScaledPhase
