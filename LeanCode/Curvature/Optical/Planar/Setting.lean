import Curvature.Sharp.Setting
import Curvature.Optical.Planar.Connection
import Curvature.Optical.Estimates.RayRepresentatives.Supremum

/-!
# The planar setting and its coordinate hypotheses

For `st:planar:setting` and `st:fm095-1:setting`, the product essential
supremum agrees with the literal supremum by two uses of continuity.
Only the density hypothesis is needed to enter the sharp trace setting.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.Geometry

open Sharp (X slab xt)
open Sharp.Frame (SlabField Basis₂ Slab Smooth frameLength densityBound basis Word components
  components_apply components_append words Spatial.array TimeConnection)
open Sharp.Frame.SlabField (vector coordinate)
open Tensor (transition transition_id transition_comp transition_inv frameMatrix)
open Heat.Plane (Comparable)

variable {K T t : ℝ} (A : Geometry K T) {p q : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open scoped Matrix

theorem density (t : ℝ) (x : X) :
    K⁻¹ ≤ (A.P t).ρ x ∧ (A.P t).ρ x ≤ K := (A.P t).density x

theorem covector (t : ℝ) (x v : X) :
    (√K)⁻¹ * ‖v‖ ≤ √(v.ofLp ⬝ᵥ ((A.P t).matrix x)⁻¹ *ᵥ v.ofLp) ∧
    √(v.ofLp ⬝ᵥ ((A.P t).matrix x)⁻¹ *ᵥ v.ofLp) ≤ √K * ‖v‖ := by
  obtain ⟨hl,hu⟩ := ((A.P t).det_and_inverse x).2 v
  have hk := (A.P t).pos
  have h₁ := Real.sqrt_le_sqrt hl
  have h₂ := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_mul (inv_pos.mpr hk).le,Real.sqrt_inv,Real.sqrt_sq (norm_nonneg _)] at h₁
  rw [Real.sqrt_mul hk.le,Real.sqrt_sq (norm_nonneg _)] at h₂
  exact ⟨h₁,h₂⟩

theorem magnitude_continuous {F : SlabField p q} (hf : Smooth T F) :
    ContinuousOn (A.magnitude F) (strip T) :=
  (A.smooth_entries hf).continuousOn.norm

theorem slab_essSup {f : Base → ℝ} (ht : 0 < T) (hf : ContinuousOn f (strip T)) :
    eLpNorm f ⊤ (slab T) = ⨆ z ∈ strip T, ‖f z‖ₑ := by
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  let b := essSup (fun z => ‖f z‖ₑ) (slab T)
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le ?_)
  · rw [Sharp.slab_closed]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
    exact le_iSup₂_of_le z hz le_rfl
  · rintro ⟨t,x⟩ ht'
    have h : ∀ᵐ r ∂Sharp.time T, ‖f (r,x)‖ₑ ≤ b := by
      have hh := ENNReal.ae_le_essSup (μ := slab T) (fun z => ‖f z‖ₑ)
      filter_upwards [Measure.ae_ae_of_ae_prod hh,ae_restrict_mem measurableSet_Icc] with r hr hrt
      have hc : Continuous (fun y => f (r,y)) := continuousOn_univ.mp
        (hf.comp (f := fun y => (r,y)) (continuousOn_const.prodMk continuousOn_id)
          (fun _ _ => ⟨hrt,trivial⟩))
      apply le_trans (le_iSup (fun y => ‖f (r,y)‖ₑ) x)
      rw [RayRepresentatives.length_essential hc,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
      exact essSup_le_of_ae_le _ hr
    have hc : ContinuousOn (fun s => f (s,x)) (Icc 0 T) :=
      hf.comp (f := fun s => (s,x)) (continuousOn_id.prodMk continuousOn_const)
        (fun _ hs => ⟨hs,trivial⟩)
    have hu := essSup_le_of_ae_le b h
    rw [Sharp.Frame.time_essSup ht hc.enorm] at hu
    exact (le_iSup₂_of_le t ht'.1 le_rfl).trans hu

theorem time_max {F : SlabField p q} (hf : Smooth T F) (x : X) :
    essSup (fun r => ‖A.magnitude F (r,x)‖ₑ) (Sharp.time T) =
      ⨆ r ∈ Icc 0 T, ‖A.magnitude F (r,x)‖ₑ := by
  have hc : ContinuousOn (fun r => A.magnitude F (r,x)) (Icc 0 T) :=
    (A.magnitude_continuous hf).comp (f := fun r => (r,x))
      (continuousOn_id.prodMk continuousOn_const) fun _ hr => ⟨hr,trivial⟩
  exact Sharp.Frame.time_essSup A.time.1 hc.enorm

theorem measurable_max {F : SlabField p q} (hf : Smooth T F) :
    Measurable (fun x => ⨆ r ∈ Icc 0 T, ENNReal.ofReal (A.magnitude F (r,x))) :=
  Sharp.Frame.measurable_timeSup A.time.1 (A.magnitude_continuous hf)

theorem coordSup_eq (hρ : A.Density) (a : Fin 2) :
    (A.toSlab hρ).coordSup a = eLpNorm (A.magnitude (coordinate a)) ⊤ (slab T) :=
  (slab_essSup A.time.1 (A.magnitude_continuous (SlabField.smooth_coordinate a))).symm

theorem coordinateSum_eq (hρ : A.Density) :
    (A.toSlab hρ).coordinateSum (A.timeConnection hρ) = A.coordSize := by
  unfold Slab.coordinateSum coordSize
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [A.coordSup_eq hρ]
  rfl

theorem sharp_coordinates (h : A.Coordinates) :
    (A.toSlab h.density).CoordinateBounds (A.timeConnection h.density) :=
  ⟨(A.coordinateSum_eq h.density).trans_le h.vectors,h.initial⟩

theorem sharp_setting (hρ : A.Density) (ht : t ∈ Icc 0 T) :
    ((A.toSlab hρ).leaf t ht).density ∧
    eLpNorm (frameLength (A.P t) (A.e t)) 4 volume ≤ ENNReal.ofReal K ∧
    ∀ (F : SlabField p q), Smooth T F → ∀ x : X,
      HasDerivWithinAt (fun r => A.entries F (r,x)) (A.entries (A.Dt F) (t,x)) (Icc 0 T) t :=
  ⟨(A.toSlab hρ).leaf_density ht,(A.toSlab hρ).leaf_bound ht,
    fun _ hf x => A.components_time hf ht x⟩

end Curvature.Optical.Planar.Geometry
