import Curvature.ProductSlab.ShortWave.Window

/-!
# Classical norms of the left pair and of the source

For Theorem `st:a25-short-atoms:wave`. A class in `Ḣ¹` with a smooth real representative on a slice
has the classical gradient length almost everywhere. Hence `‖F‖ = ‖dF‖_{L²(dV;I)}` and
`∫_I ‖dF(s)‖_{2,s}ds` are the norms of the classical gradient of `□φ` over I, and the graph norm of
the left pair is `‖∇²φ(a)‖₂ + ‖d(Tφ)(a)‖₂ + η‖dφ(a)‖₂`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Impulse (shrink shrink_ae windowIn windowLeft)
open Optical.NormalizedPhase.Interval
open Optical.ReferenceCut
open Restart.Completed (HomOne Graph cov differential length leafVolume leafVolume_ac sizeTwo sizeZ)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} {ψ : W.J × Space → ℝ}

/-- A class with a smooth real representative on a slice has the classical gradient length. -/
theorem real_length (hψ : SmoothScalar A ψ) (t : W.J) {v : HomOne}
    (hv : v.value =ᵐ[volume] fun x => (ψ (t,x) : ℂ)) : ∀ᵐ x,
      length (D.leaf t x) (cov (v.gradient x)) = gradLen (D.setting W) ψ (t,x) := by
  have hf := lift_smooth (W := W) hψ
  have hv' : v.value =ᵐ[volume] fun x => lift ψ (t,x) :=
    hv.trans (.of_forall fun x => (lift_incl ψ (t,x)).symm)
  filter_upwards [(slice_gradient hf t hv').1] with x hx
  have h := D.herm_grad hf t x
  rw [lift_comp] at h
  exact (congrArg (length (D.leaf t x)) hx).trans
    (h.symm.trans (congrFun (herm_gradLen_real (D.setting W) ψ) (t,x)))

/-- The two norms of a source with a smooth real representative on almost every slice. -/
theorem real_source (hψ : SmoothScalar A ψ) {G : ℝ → HomOne}
    (hG : ∀ᵐ t : W.J ∂W.dt, (G t.val).value =ᵐ[volume] fun x => (ψ (t,x) : ℂ)) :
    D.homNorm W G = D.total W 2 (gradLen (D.setting W) ψ) ∧
      D.homTime W G = D.mixed W 1 2 (gradLen (D.setting W) ψ) := by
  constructor
  · refine Framed.sq_inj ?_
    rw [Framed.homNorm_sq,← W.lintegral_dt,
      D.total_square W (gradLen_continuous (D.setting W) hψ).measurable.enorm]
    refine lintegral_congr_ae ?_
    filter_upwards [hG] with t ht
    rw [Framed.homSlice,← D.volume_form W t,← D.leaf_eq W t]
    refine lintegral_congr_ae (leafVolume_ac.ae_le ?_)
    filter_upwards [real_length (D := D) hψ t ht] with x hx
    rw [hx,mul_comm,← D.lapseAt_eq W (t,x)]
    rfl
  · rw [Framed.homTime,← W.lintegral_dt,Framed.mixed,Framed.timeNorm,
      eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr_ae ?_
    filter_upwards [hG] with t ht
    rw [enorm_eq_self,D.norm_leaf W]
    exact eLpNorm_congr_ae (leafVolume_ac.ae_le (real_length (D := D) hψ t ht))

namespace Entry

variable {φ : D.full.J × Space → ℝ} {θ : Ioc (0:ℝ) 1} {y : C(Icc 0 S, Graph θ)}
  {F : HomForcing 0 S} (H : Entry D.toFramed φ y F) (I : Window S)
include H

/-- The restricted source is the classical wave operator of the restricted function. -/
theorem window_source : ∀ᵐ t : I.J ∂I.dt, (shrink I.sub F t.val).value =ᵐ[volume]
    fun x => ((D.setting I).box (D.over I φ) (t,x) : ℂ) := by
  have h₁ : ∀ᵐ t ∂stripTime I.a I.b, ∀ ht : t ∈ Icc 0 S, (F t).value =ᵐ[volume]
      fun x => ((D.setting D.full).box φ (⟨t,ht⟩,x) : ℂ) :=
    ae_mono (Measure.restrict_mono I.sub le_rfl) (ae_strip (W := D.full) H.source)
  filter_upwards [ae_window I h₁,ae_window I (shrink_ae I.sub F)] with t k₁ k₂
  rw [k₂]
  refine (k₁ (I.sub t.2)).trans (.of_forall fun x => ?_)
  exact congrArg Complex.ofReal (D.box_cut (V := I) (W := D.full) I.sub H.smooth (t,x)).symm

/-- The norms of the source with the classical gradient of `□φ`. -/
theorem source_norms : D.homNorm I (shrink I.sub F) =
      D.total I 2 (gradLen (D.setting I) ((D.setting I).box (D.over I φ))) ∧
    D.homTime I (shrink I.sub F) =
      D.mixed I 1 2 (gradLen (D.setting I) ((D.setting I).box (D.over I φ))) :=
  real_source (Atoms.smooth_box (D.setting I) (over_smooth I H.smooth)) (H.window_source I)

/-- The norm of the left pair with the classical derivatives of φ. -/
theorem left_norm (hc : CommonChart D D.full Λ K ε M η) (t : I.J) :
    sizeTwo (D.leaf t) (y (windowIn I t)) +
        ENNReal.ofReal η * sizeZ (D.leaf t) (Graph.position (y (windowIn I t))) =
      D.norm I 2 (hessLen (D.setting I) (D.over I φ)) t +
        D.norm I 2 (gradLen (D.setting I) ((D.setting I).T (D.over I φ))) t +
          ENNReal.ofReal η * D.norm I 2 (gradLen (D.setting I) (D.over I φ)) t := by
  have hw := H.window I
  have h₁ := hw.cap_size t (hc.restrict I.sub).1.cut
  have h₂ := (hw.spatial t).2.1
  rw [Framed.gradNorm,herm_gradLen_real] at h₂
  rw [Framed.hessNorm,Framed.gradTimeNorm,herm_hessLen_real,herm_gradT_real] at h₁
  rw [← h₁,h₂]
  rfl

end Entry

end Curvature.ProductSlab
