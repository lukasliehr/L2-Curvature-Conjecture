import Curvature.Measure.SliceBounds
import Curvature.Optical.MassiveShear.Norms

/-!
# Bounds of continuous fields at every time

For `st:a19-massive-shear:setting`. Every nonempty relatively open subset of a face has positive
measure, so the bound of a continuous field in `L^∞(H)` holds at every point, the caps included.
The sectional `L^p` norms with `p < ∞` of a continuous field are Borel in the time by Tonelli and
lower semicontinuous by Fatou, so their essential supremum bounds every section.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Sharp (X)

private theorem on_subtype {W : Type*} [TopologicalSpace W] {s : ℝ} {g : ℝ × X → W}
    (hg : ContinuousOn g (ClosedData.cylinder 0 s X)) :
    Continuous fun q : Icc 0 s × X => g (q.1,q.2) :=
  hg.comp_continuous (continuous_subtype_val.prodMap continuous_id) fun q =>
    ⟨q.1.property,mem_univ _⟩

section Setting

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [NormedAddCommGroup V]
    {s : ℝ} (H : Hodge.Setting s E M) {f : ℝ × X → V}
    (hf : ContinuousOn f (ClosedData.cylinder 0 s X))
include hf

/-- A bound in `L^∞(H,dt dA)` of a continuous field holds at every point of the face. -/
theorem everywhere_le {C : ℝ≥0∞} (h : eLpNorm f ⊤ (CutTrace.areaSlab H) ≤ C) {z : ℝ × X}
    (hz : z ∈ ClosedData.cylinder 0 s X) : ‖f z‖ₑ ≤ C := by
  let μ : Measure (ℝ × X) := volume.restrict (Icc 0 s ×ˢ univ)
  have hJ : Measurable fun y : Icc (0:ℝ) s ×ˢ (univ : Set X) => ENNReal.ofReal (H.J y) :=
    (ENNReal.continuous_ofReal.comp_continuousOn H.J_smooth.continuousOn).restrict.measurable
  have hm : AEMeasurable (fun y => ENNReal.ofReal (H.J y)) μ :=
    (aemeasurable_restrict_iff_comap_subtype (measurableSet_Icc.prod .univ)).mpr hJ.aemeasurable
  have ha : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ C := by
    have h₁ : ∀ᵐ y ∂CutTrace.areaSlab H, ‖f y‖ₑ ≤ C := by
      rw [eLpNorm_exponent_top] at h
      exact ae_le_eLpNormEssSup.mono fun y hy => hy.trans h
    rw [CutTrace.areaSlab,Sharp.slab_closed,ae_withDensity_iff' hm] at h₁
    filter_upwards [h₁,ae_restrict_mem (measurableSet_Icc.prod .univ)] with y hy hy'
    exact hy (ENNReal.ofReal_pos.mpr (H.J_pos hy')).ne'
  have hc : ContinuousOn (fun y => ‖f y‖ₑ) (Icc 0 s ×ˢ univ) := hf.enorm
  have he : (fun y => ‖f y‖ₑ) =ᵐ[μ] fun y => min ‖f y‖ₑ C :=
    ha.mono fun _ hy => (min_eq_left hy).symm
  have hs : Icc 0 s ×ˢ (univ : Set X) ⊆ closure (interior (Icc 0 s ×ˢ univ)) := by
    rw [interior_prod_eq,interior_Icc,interior_univ,closure_prod_eq,closure_univ,
      closure_Ioo H.time.1.ne]
  exact min_eq_left_iff.mp
    (Measure.eqOn_of_ae_eq he hc (hc.inf continuousOn_const) hs hz).symm

/-- The sectional norms are Borel in the time and lower semicontinuous. -/
theorem sections_regular {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    Measurable (fun t : Icc 0 s => eLpNorm (fun y => f (t.val,y)) p (H.area t)) ∧
    LowerSemicontinuous (fun t : Icc 0 s => eLpNorm (fun y => f (t.val,y)) p (H.area t)) := by
  have h0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  let I (q : Icc 0 s × X) : ℝ≥0∞ :=
    ENNReal.ofReal (H.J (q.1,q.2)) * ‖f (q.1,q.2)‖ₑ ^ p.toReal
  have hJ : Continuous fun q : Icc 0 s × X => ENNReal.ofReal (H.J (q.1,q.2)) :=
    ENNReal.continuous_ofReal.comp (on_subtype H.J_smooth.continuousOn)
  have hq : Continuous fun q : Icc 0 s × X => ‖f (q.1,q.2)‖ₑ ^ p.toReal :=
    ENNReal.continuous_rpow_const.comp (on_subtype hf).enorm
  have hI : Measurable I := hJ.measurable.mul hq.measurable
  have hl : LowerSemicontinuous fun t : Icc 0 s => ∫⁻ x, I (t,x) := by
    refine lowerSemicontinuous_iff_le_liminf.mpr fun t => ?_
    refine (lintegral_mono fun x => ?_).trans
      (lintegral_liminf_le fun u => hI.comp (measurable_const.prodMk measurable_id))
    have hx : Continuous fun u : Icc 0 s => (u,x) := continuous_id.prodMk continuous_const
    have h₁ : Tendsto (fun u : Icc 0 s => I (u,x)) (𝓝 t) (𝓝 (I (t,x))) :=
      ENNReal.Tendsto.mul ((hJ.comp hx).tendsto t) (.inr (ENNReal.rpow_lt_top_of_nonneg h0.le
        enorm_ne_top).ne) ((hq.comp hx).tendsto t) (.inr ENNReal.ofReal_ne_top)
    exact h₁.liminf_eq.ge
  have he : (fun t : Icc 0 s => eLpNorm (fun y => f (t.val,y)) p (H.area t)) =
      (fun a : ℝ≥0∞ => a ^ (1/p.toReal)) ∘ fun t : Icc 0 s => ∫⁻ x, I (t,x) := by
    funext t
    have hx : Measurable fun x : X => (t,x) := measurable_const.prodMk measurable_id
    have hd := lintegral_withDensity_eq_lintegral_mul volume (hJ.measurable.comp hx)
      (hq.measurable.comp hx)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',Hodge.Geometry.area]
    exact congrArg (fun a : ℝ≥0∞ => a ^ (1/p.toReal)) hd
  rw [he]
  exact ⟨ENNReal.continuous_rpow_const.measurable.comp hI.lintegral_prod_right',
    ENNReal.continuous_rpow_const.comp_lowerSemicontinuous hl
      fun _ _ h => ENNReal.rpow_le_rpow h (by positivity)⟩

/-- The essential supremum in time of the sectional norm of a continuous field is the supremum
over all sections, the caps included. -/
theorem sections_sup {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    (⨆ t ∈ Icc 0 s, eLpNorm (fun y => f (t,y)) p (H.area t)) =
      essSup (fun t => eLpNorm (fun y => f (t,y)) p (H.area t)) (volume.restrict (Icc 0 s)) := by
  rw [← restrict_Ioo_eq_restrict_Icc,← SliceBounds.dt_map,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).essSup_map_measure,← iSup_subtype'']
  exact SliceBounds.time_sup H.time.1 (sections_regular H hf hp hp').2

/-- An essential bound in time of the sectional norm bounds each section. -/
theorem section_le {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {C : ℝ≥0∞}
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 s), eLpNorm (fun y => f (t,y)) p (H.area t) ≤ C) {t : ℝ}
    (ht : t ∈ Icc 0 s) : eLpNorm (fun y => f (t,y)) p (H.area t) ≤ C :=
  (le_iSup₂_of_le t ht le_rfl).trans
    ((sections_sup H hf hp hp').trans_le (essSup_le_of_ae_le C h))

end Setting

namespace Face

open Angular (Sphere Space)

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ) {g : ℝ × Space → ℝ}
    (hg : ContinuousOn (g ∘ F.Φ) (ClosedData.cylinder 0 S X))
include hg

/-- A magnitude bounded in `L^∞(H)` has this bound at every point, the caps included. -/
theorem bulk_everywhere {K : ℝ} (hK : 0 ≤ K) (h : F.bulk ⊤ g ≤ ENNReal.ofReal K) {z : ℝ × X}
    (hz : z ∈ ClosedData.cylinder 0 S X) : |g (F.Φ z)| ≤ K := by
  have := everywhere_le F.setting hg h hz
  rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hK] at this

/-- The sectional norms are bounded at every time by their essential supremum. -/
theorem leaf_everywhere {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {C : ℝ≥0∞}
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 S), F.leaf p g t ≤ C) {t : ℝ} (ht : t ∈ Icc 0 S) :
    F.leaf p g t ≤ C := section_le F.setting hg hp hp' h ht

end Face
end Curvature.Optical.MassiveShear
