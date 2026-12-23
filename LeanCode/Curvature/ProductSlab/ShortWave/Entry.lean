import Curvature.ProductSlab.CapSeries.Result
import Curvature.ProductSlab.Completed.WaveRestrict
import Curvature.ProductSlab.Completed.WaveTraces
import Curvature.ProductSlab.ShortWave.Lift

/-!
# Smooth entries on a prefix

For Theorem `st:a25-short-atoms:wave`. An entry is a smooth real function φ on the product with
`(φ,Tφ) ∈ C([0,S];E_*)` and `□φ ∈ L²([0,S],dt;Ḣ¹)` in the `L⁶(dx)` realization. Its path solves the
weak wave equation. On every closed interval it is therefore the completed wave from its left pair
and the restricted source. The slice norms of the path are the norms of the classical derivatives.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Impulse (ShortChart ShortData shrink shrink_ae windowIn windowLeft window_transfer)
open Optical.NormalizedPhase.Interval
open Optical.ReferenceCut
open Restart.Completed (HomOne Graph ofFunction sizeZ)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {θ : Ioc (0:ℝ) 1}

/-- A smooth real function φ on the prefix, the path `y = (φ,Tφ)` in `C([0,S];E_*)` and the source
`F = □φ` in `L²([0,S],dt;Ḣ¹)`, in the `L⁶(dx)` realization of the slices. -/
structure Entry (D : Framed S) (φ : D.full.J × Space → ℝ) (y : C(Icc 0 S, Graph θ))
    (F : HomForcing 0 S) : Prop where
  smooth : SmoothScalar A φ
  position : ∀ t : D.full.J, (Graph.position (y t)).value =ᵐ[volume] fun x => (φ (t,x) : ℂ)
  velocity : ∀ t : D.full.J, (Graph.velocity (y t)).value =ᵐ[volume]
    fun x => ((D.setting D.full).T φ (t,x) : ℂ)
  source : ∀ᵐ t : D.full.J ∂D.full.dt, (F t.val).value =ᵐ[volume]
    fun x => ((D.setting D.full).box φ (t,x) : ℂ)

/-- The restriction of a function on the prefix to a window. -/
abbrev Framed.over (D : Framed S) (I : Window S) (φ : D.full.J × Space → ℝ) : I.J × Space → ℝ :=
  φ ∘ cut (K := I.J) (J := D.full.J) I.sub

theorem over_smooth {D : Framed S} (I : Window S) {φ : D.full.J × Space → ℝ}
    (hφ : SmoothScalar A φ) : SmoothScalar A (D.over I φ) := by
  have he : D.over I φ = ext φ ∘ incl := funext fun q => (ext_incl φ (cut I.sub q)).symm
  have hs : Optical.Slab.side I.J.carrier Space ⊆ Optical.Slab.side D.full.J.carrier Space :=
    prod_mono_left I.sub
  rw [he]
  refine smooth_scalar fun z hz => ?_
  obtain ⟨U,g,hU,hm,hg,h⟩ := ext_smooth hφ z (hs hz)
  exact ⟨U,g,hU,hm,hg,h.filter_mono (nhdsWithin_mono z hs)⟩

/-- A statement for almost every point of a window as one for almost every time of the strip. -/
theorem ae_strip {W : Window S} {P : W.J → Prop} (h : ∀ᵐ t ∂W.dt, P t) :
    ∀ᵐ t ∂stripTime W.a W.b, ∀ ht : t ∈ Icc W.a W.b, P ⟨t,ht⟩ := by
  have hm : Measure.map Subtype.val W.dt = stripTime W.a W.b :=
    map_comap_subtype_coe measurableSet_Icc volume
  rw [← hm]
  refine ((MeasurableEmbedding.subtype_coe measurableSet_Icc).ae_map_iff).mpr ?_
  filter_upwards [h] with t ht _ using ht

section Equation

variable {D : Framed S} {φ : D.full.J × Space → ℝ} {y : C(Icc 0 S, Graph θ)} {F : HomForcing 0 S}
  (H : Entry D φ y F) {lam K : ℝ}
include H

theorem Entry.lift_smooth : ContDiffOn ℝ ∞ (lift φ) (strip 0 S) :=
  Curvature.ProductSlab.lift_smooth (W := D.full) H.smooth

/-- The path of an entry solves the weak wave equation on the interior of the prefix. -/
theorem Entry.equation (hc : D.Cut D.full lam K) : WaveEquation hc.whole
    (graphPosition hc.whole.lt.le y) (graphVelocity hc.whole.lt.le y) fun t => (F t).value := by
  have hf := H.lift_smooth
  obtain ⟨h₁,h₂⟩ := smooth_waveCurve hc.whole hf
  have hp : ∀ t ∈ Icc 0 S, graphPosition hc.whole.lt.le y t =ᵐ[volume] fun x => lift φ (t,x) := by
    intro t ht
    rw [graphPosition,projIcc_of_mem hc.whole.lt.le ht]
    refine (H.position ⟨t,ht⟩).trans (.of_forall fun x => ?_)
    exact (lift_incl φ (⟨t,ht⟩,x)).symm
  have hv : ∀ t ∈ Icc 0 S, graphVelocity hc.whole.lt.le y t =ᵐ[volume]
      fun x => hc.whole.vel (lift φ) (t,x) := by
    intro t ht
    rw [graphVelocity,projIcc_of_mem hc.whole.lt.le ht]
    refine (H.velocity ⟨t,ht⟩).trans (.of_forall fun x => ?_)
    exact (real_vel (W := D.full) hf (lift_incl φ) (⟨t,ht⟩,x) hc).symm
  have e₁ : stripDist 0 S (graphPosition hc.whole.lt.le y) =
      stripDist 0 S fun t x => lift φ (t,x) :=
    (strip_congr h₁.position fun t ht => (hp t ht).symm).symm
  constructor
  · rw [e₁,h₁.time]
    refine strip_congr (h₁.velocity.smul hc.whole.smooth_n.continuousOn) fun t ht => ?_
    filter_upwards [hv t ht] with x hx
    rw [hx]
    rfl
  · rw [e₁,h₂]
    have hw : LocalCurve 0 S fun t x => hc.whole.wave (lift φ) (t,x) :=
      LocalCurve.of_continuous (Framed.Cut.wave_smooth (W := D.full) hf hc).continuousOn
    obtain ⟨g,hg⟩ := hw.joint
    refine stripDist_congr hg (hw.locally hg) ?_
    filter_upwards [ae_strip (W := D.full) H.source,ae_restrict_mem measurableSet_Icc] with t h ht
    refine EventuallyEq.symm ((h ht).trans (.of_forall fun x => ?_))
    exact (real_wave (W := D.full) hf (lift_incl φ) (⟨t,ht⟩,x) hc).symm

end Equation

end Curvature.ProductSlab
