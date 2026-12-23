import Curvature.FIO.Face.SourceDerivative
import Curvature.Optical.Estimates.RayRepresentatives.Supremum

/-!
# Ray maxima and sections of a signed prefix

For Lemma `st:fd147-3:cut-heat`, step 3. On a signed prefix with face data the norm `𝖲` in the
transported labels is monotone, homogeneous and subadditive on functions which are continuous on the
closed slab. On a closed ray of positive length the essential supremum of a continuous function
bounds each of its values. Hence the `L²(dA_t)` norm on every section, also at the two time caps, is
at most `√K_f` times the norm `𝖲`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.SignedPrefix.FaceInput

open Angular (Space Sphere)
open FIO.Face (OpticalFace levelSet prefixFace prefix_normS)
open Optical Optical.AngularGeometry
open TransportCap (Plane SliceChart)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    {Kf Raff : ℝ} (h : X.FaceInput Kf Raff) {f g : ℝ × Space → ℝ}
include h

/-- The length of a function which is continuous on the slab has a Borel pull-back to a face. -/
theorem exists_length (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) (v : ℝ) (θ : Sphere) :
    ∃ F : ℝ × Plane → ℝ≥0∞, Measurable F ∧
      ∀ w ∈ Icc 0 S ×ˢ (univ : Set Plane), F w = ‖f ((prefixFace h θ).chart v w)‖ₑ := by
  refine (prefixFace h θ).exists_pullback v (F := fun q => ‖f q‖ₑ) ?_
  have h₁ : ContinuousOn f (levelSet (FIO.Face.prefixSlab h) θ v) :=
    hf.mono fun q hq => ⟨hq.1,mem_univ _⟩
  exact (continuousOn_iff_continuous_restrict.mp h₁).measurable.enorm

/-- The norm `𝖲` is monotone and homogeneous. -/
theorem ray_dom (hg : ContinuousOn g (Icc 0 S ×ˢ univ)) {a : ℝ} (ha : 0 ≤ a)
    (hfg : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → |f q| ≤ a * |g q|) (v : ℝ) (θ : Sphere) :
    (X.charts.chart θ).faceR v f ≤ ENNReal.ofReal a * (X.charts.chart θ).faceR v g := by
  obtain ⟨G,hG,eG⟩ := h.exists_length hg v θ
  rw [← prefix_normS h,← prefix_normS h]
  have e₁ : (prefixFace h θ).normS v g = ChartNorm.S.eval S 1 G :=
    (ChartNorm.S.congr (ChartNorm.ae_chart eG)).symm
  rw [e₁]
  refine le_trans (ChartNorm.S.mono fun w hw => ?_) (ChartNorm.S.smul a.toNNReal hG).le
  rw [eG w hw,Real.enorm_eq_ofReal_abs,Real.enorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal (hfg _ hw.1)).trans_eq (ENNReal.ofReal_mul ha)

/-- The norm `𝖲` is subadditive. -/
theorem ray_add (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) (hg : ContinuousOn g (Icc 0 S ×ˢ univ))
    (v : ℝ) (θ : Sphere) : (X.charts.chart θ).faceR v (fun q => f q + g q) ≤
      (X.charts.chart θ).faceR v f + (X.charts.chart θ).faceR v g := by
  obtain ⟨F,hF,eF⟩ := h.exists_length hf v θ
  obtain ⟨G,hG,eG⟩ := h.exists_length hg v θ
  rw [← prefix_normS h,← prefix_normS h,← prefix_normS h]
  have e₁ : (prefixFace h θ).normS v f = ChartNorm.S.eval S 1 F :=
    (ChartNorm.S.congr (ChartNorm.ae_chart eF)).symm
  have e₂ : (prefixFace h θ).normS v g = ChartNorm.S.eval S 1 G :=
    (ChartNorm.S.congr (ChartNorm.ae_chart eG)).symm
  rw [e₁,e₂]
  refine le_trans (ChartNorm.S.mono fun w hw => ?_) (ChartNorm.S.add_le hF hG)
  rw [Pi.add_apply,eF w hw,eG w hw]
  exact enorm_add_le _ _

omit h in
/-- The value of a continuous function on a section is bounded by its norm on the whole ray. -/
theorem ray_value (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ)
    (θ : Sphere) : eLpNorm (fun y => f (t,(X.charts.chart θ).x t (v,y))) 2 volume ≤
      (X.charts.chart θ).faceR v f := by
  refine eLpNorm_mono_enorm fun y => ?_
  rw [enorm_eq_self]
  have h₁ : ContinuousOn (fun s => f ((X.charts.chart θ).point (s,(v,y)))) (Icc 0 S) := by
    refine hf.comp (continuousOn_id.prodMk ?_) fun s hs => ⟨hs,mem_univ _⟩
    exact fun s hs => ((X.charts.chart θ).ray (v,y) s hs).continuousWithinAt
  refine le_trans ?_ (RayRepresentatives.time_length X.datum.pos h₁).le
  exact le_iSup₂_of_le t ht le_rfl

/-- `‖f(t)‖_{L²(P_t)} ≤ √K_f 𝖲(f)` at every time of the closed interval. -/
theorem section_le (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ)
    (θ : Sphere) : eLpNorm (fun x => f (t,x)) 2 (X.area t v θ) ≤
      ENNReal.ofReal Kf ^ (1/2:ℝ) * (X.charts.chart θ).faceR v f := by
  obtain ⟨e,hd⟩ := h.density ht v θ
  let a := h.chart θ
  have hx : Continuous fun y : Plane => a.x t (v,y) :=
    (a.smooth_x t ht).continuous.comp (Continuous.prodMk_right v)
  have hF : Continuous fun x : Space => f (t,x) :=
    hf.comp_continuous (Continuous.prodMk_right t) fun x => ⟨ht,mem_univ x⟩
  have h₁ : X.area t v θ ≤ ENNReal.ofReal Kf • (volume : Measure Plane).map
      fun y => a.x t (v,y) := by
    rw [e,← Measure.map_smul]
    refine Measure.map_mono ?_ hx.measurable
    refine (withDensity_mono (.of_forall fun y => ENNReal.ofReal_le_ofReal (hd y).2)).trans_eq ?_
    exact withDensity_const _
  refine (eLpNorm_mono_measure _ h₁).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top (by simp),smul_eq_mul]
  have e₂ : (1 / (2:ℝ≥0∞)).toReal = 1/2 := by simp
  rw [e₂]
  refine mul_le_mul_right ?_ _
  rw [eLpNorm_map_measure hF.aestronglyMeasurable hx.aemeasurable]
  exact ray_value hf ht v θ

end Curvature.Aggregation.SignedPrefix.FaceInput
