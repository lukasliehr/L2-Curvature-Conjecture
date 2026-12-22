import Curvature.Optical.Planar.Euclidean
import Curvature.Sharp.SingleBlock.Path

/-!
# Absolute integration and continuity on the same rays

For `st:fd112-2:integrated` use the scalar majorant of the vector
product. Its L² estimate requires only the intrinsic mixed norm
of the coefficient in orthonormal coordinates. No summability of
the Fourier blocks is required for continuity.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Integrated

open Sharp (X Cutoff xt time slab Q majorant primitive)
open Planar.Euclidean (Output)
open Fourier.ProductL2 (slice slice_of_ae)

variable {s : ℝ} {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : V →L[ℝ] W →L[ℝ] E) {v : ℝ × X → V} {w : ℝ × X → W}

def term (v : ℝ × X → V) (w : ℝ × X → W) (z : ℝ × X) := B (v z) (w z)

theorem measurable {μ : Measure (ℝ × X)} (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (term B v w) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((B.continuous.comp_aestronglyMeasurable hv).prodMk hw)

theorem integrable {μ : Measure (ℝ × X)} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    Integrable (term B v w) μ := by
  refine memLp_one_iff_integrable.mp ⟨measurable B hv.1 hw.1,?_⟩
  exact (eLpNorm_le_mul_of_ae_le_mul (p := 2) (q := 2) hv.1 hw.1 (norm_nonneg B)
    (.of_forall fun z => B.le_opNorm₂ _ _)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2) hw.2)

theorem local_integrable (hv : AEStronglyMeasurable v (slab s)) (hq : Q s v < ⊤)
    (hw : MemLp w 2 (slab s)) : LocallyIntegrable (term B v w) (slab s) := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  let A := Prod.snd '' K
  have ha : volume A < ⊤ := (hK.image continuous_snd).measure_lt_top
  apply IntegrableOn.mono_set (t := univ ×ˢ A) _ (fun z hz => ⟨trivial,⟨z,hz,rfl⟩⟩)
  have he : (slab s).restrict (univ ×ˢ A) = (time s).prod (volume.restrict A) := by
    rw [← Measure.restrict_univ (μ := time s),Measure.prod_restrict,slab]
  rw [IntegrableOn,he]
  exact integrable B (Sharp.finite_spatial hv hq ha)
    (hw.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))

theorem majorant_bound (hv : StronglyMeasurable v) (hw : StronglyMeasurable w) :
    eLpNorm (majorant s (term B v w)) 2 volume ≤
      ‖B‖ₑ * Q s v * eLpNorm w 2 (slab s) := by
  rw [← Sharp.xt_two hw.aestronglyMeasurable,xt]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
    (Sharp.measurable_xt s hw 2).aestronglyMeasurable ?_
  filter_upwards [Sharp.ray_le s v] with x hx
  rw [enorm_eq_self,enorm_eq_self,majorant,← eLpNorm_one_eq_lintegral_enorm,← ofReal_norm]
  have h := eLpNorm_le_mul_of_ae_le_mul (p := 2) (q := 2) (r := 1)
    (μ := time s) (f := fun t => v (t,x)) (g := fun t => w (t,x))
    (h := fun t => term B v w (t,x))
    (hv.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    (hw.comp_measurable measurable_prodMk_right).aestronglyMeasurable (norm_nonneg B)
    (.of_forall fun _ => B.le_opNorm₂ _ _)
  exact h.trans (mul_le_mul_left (mul_le_mul_right hx _) _)

theorem absolute (hv : AEStronglyMeasurable v (slab s)) (hw : MemLp w 2 (slab s))
    (hq : Q s v < ⊤) :
    Output s (term B v w) ∧ (⨆ t ∈ Icc 0 s, eLpNorm
      (fun x => primitive s (term B v w) (t,x)) 2 volume) ≤ ‖B‖ₑ * Q s v * eLpNorm w 2 (slab s) := by
  let f := term B (hv.mk v) (hw.1.mk w)
  have hf : StronglyMeasurable f :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      ((B.continuous.comp_stronglyMeasurable hv.stronglyMeasurable_mk).prodMk
        hw.1.stronglyMeasurable_mk)
  have he : term B v w =ᵐ[slab s] f :=
    (hv.ae_eq_mk.and hw.1.ae_eq_mk).mono fun _ hz => congrArg₂ (fun a b => B a b) hz.1 hz.2
  have hh : eLpNorm (majorant s f) 2 volume ≤ ‖B‖ₑ * Q s v * eLpNorm w 2 (slab s) := by
    rw [Sharp.Q_congr hv.ae_eq_mk,eLpNorm_congr_ae hw.1.ae_eq_mk]
    exact majorant_bound B hv.stronglyMeasurable_mk hw.1.stronglyMeasurable_mk
  have hi := hh.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top hq) hw.2)
  refine ⟨Output.congr ?_ he.symm,(Sharp.primitive_sup _ _ _).trans
    ((eLpNorm_congr_ae (Sharp.majorant_congr he)).trans_le hh)⟩
  refine ⟨?_,fun t _ => Sharp.primitive_mem hf hi t,?_⟩
  · exact (Sharp.inner_finite (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (Sharp.measurable_majorant s hf) hi).mono fun _ hx => Sharp.ray_integrable hf hx
  exact (Sharp.primitiveLp_continuous ENNReal.ofNat_ne_top hf hi).congr fun t _ =>
    slice_of_ae (Sharp.primitiveLp_ae hf hi t).symm

end Curvature.Optical.Bootstrap.Integrated
