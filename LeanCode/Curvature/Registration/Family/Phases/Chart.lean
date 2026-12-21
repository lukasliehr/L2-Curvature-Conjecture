import Curvature.Registration.Family.Phases.Pullback
import Curvature.Registration.ReferenceFaces

/-!
# The phase chart in normal labels

The spatial diffeomorphism on each complete leaf is the supplied
phase chart composed with the normal label map and an orientation
preserving rotation. Both time-dependent coordinate changes have
open representatives at the two ends of the interval.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitPhase

open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
open SpatialCap (slab times)
open Bel (ChartSmooth)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {R : UnitSlab true} (P : UnitPhase R) (θ : Sphere)

open Classical in
def normalChart (t : ℝ) : X ≃ₘ^∞⟮S,S⟯ X :=
  if ht : t ∈ R.J.carrier then
    ((R.label ⟨t,ht⟩).trans (P.chart θ ⟨t,ht⟩)).trans
      (rotate θ).toContinuousLinearEquiv.toDiffeomorph
  else Diffeomorph.refl S X ∞

theorem normalChart_apply (s : R.J) (x : X) :
    P.normalChart θ s.val x = rotate θ (P.chart θ s (R.label s x)) := by
  rw [normalChart,dif_pos s.property]
  rfl

theorem normalChart_forward {z : Model} (hz : z ∈ slab) :
    P.normalChart θ z.1 z.2 = rotate θ (P.spatial θ (R.Y z)) := by
  let s : R.J := ⟨z.1,hz.1⟩
  rw [P.normalChart_apply θ s,← P.spatial_eq θ s,R.label_val]

theorem normalChart_phase {z : Model} (hz : z ∈ slab) :
    P.normalChart θ z.1 z.2 0 = P.u θ (R.Y z) := by
  rw [P.normalChart_forward θ hz,rotate_zero,P.spatial_pair]

theorem normalChart_backward (s : R.J) (x : X) :
    R.label s ((P.normalChart θ s.val).symm x) =
      (P.chart θ s).symm ((rotate θ).symm x) := by
  apply (show Function.Injective (P.chart θ s) from (P.chart θ s).injective)
  apply (rotate θ).injective
  rw [← P.normalChart_apply,Diffeomorph.apply_symm_apply,Diffeomorph.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem normalChart_inverse {z : Model} (hz : z ∈ slab) :
    (P.normalChart θ z.1).symm z.2 = R.P (P.parameter θ (z.1,(rotate θ).symm z.2)) := by
  let s : R.J := ⟨z.1,hz.1⟩
  rw [P.parameter_eq θ s,← P.normalChart_backward,← R.inverse_label,
    Diffeomorph.symm_apply_apply]

theorem normalChart_smooth :
    ChartSmooth slab (fun z => P.normalChart θ z.1 z.2) := by
  have hc : ChartSmooth slab (P.spatial θ ∘ R.Y) :=
    R.readout_smooth fun p => P.spatial_extension θ p p (mem_extChartAt_source p)
  intro z hz
  obtain ⟨g,D,ho,hm,hg,he⟩ := hc z hz
  refine ⟨rotate θ ∘ g,D,ho,hm,
    (rotate θ).toContinuousLinearEquiv.contDiff.comp_contDiffOn hg,fun y hy => ?_⟩
  exact (congrArg (rotate θ) (he hy)).trans (P.normalChart_forward θ hy.1).symm

theorem normalChart_inverse_smooth :
    ChartSmooth slab (fun z => (P.normalChart θ z.1).symm z.2) := by
  rintro ⟨s,x⟩ hz
  let H := fun z : Model => (z.1,(rotate θ).symm z.2)
  have hc : ContDiff ℝ ∞ H := contDiff_fst.prodMk
    ((rotate θ).symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  let p := P.parameter θ (H (s,x))
  have hp := mem_extChartAt_source (I := A) p
  obtain ⟨F,V,ho,hm,hF,he⟩ :=
    P.inverse_extension θ ⟨s,hz.1⟩ ((rotate θ).symm x) p hp
  let χ := chartAt X (R.P p)
  have hχ : χ ∈ maximalAtlas S ∞ X := chart_mem_maximalAtlas _
  obtain ⟨g,U,hu,hp',hg,hg'⟩ := R.readout.1 χ hχ p (mem_chart_source _ _) p hp
  let D := V ∩ F ⁻¹' U
  have hd : IsOpen D := hF.continuousOn.isOpen_inter_preimage ho hu
  have hD : H (s,x) ∈ D := by
    refine ⟨hm,?_⟩
    rw [mem_preimage,(he _ hm hz.1).2]
    exact hp'
  refine ⟨fun z => (g (F (H z))).2,H ⁻¹' D,hd.preimage hc.continuous,hD,
    ((hg.comp (hF.mono inter_subset_left) inter_subset_right).comp hc.contDiffOn
      (mapsTo_preimage _ _)).snd,fun z h => ?_⟩
  have h' : H z ∈ D := h.2
  obtain ⟨hq,hz'⟩ := he (H z) h'.1 h.1.1
  have hq' := (hg' _ hq (hz' ▸ h'.2)).2
  dsimp only
  rw [P.normalChart_inverse θ h.1]
  change (g (F (H z))).2 = _
  rw [hz',hq']
  rfl

end Curvature.Registration.UnitPhase
