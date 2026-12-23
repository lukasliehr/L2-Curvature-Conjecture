import Curvature.Optical.Lapse.Trace
import Curvature.Optical.NormalizedPhase.Labels
import Curvature.Strategy.Bootstrap.Label
import Curvature.Strategy.Selected.Phases
import Curvature.Strategy.SignedFamily.Fixed
import Curvature.Strategy.SignedFamily.Section
import Curvature.Terminal.FramedProducts

/-!
# The section areas of a phase in its global chart

For `st:a33-reference-window:fixed-caps`. For a fixed label and time the inverse of the chart
`(u, d_ω u)` in a round orthonormal cotangent basis has comparison `C`, and its first coordinate is
the level. The induced area of the section of a level is the area of the corresponding coordinate
plane. This includes both caps.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Angular (Space Sphere)
open Bel.Phase (Plane split)
open Harmonic (X volumeMeasure)
open Optical.Lapse
open Strategy (Slab Phases Sign)

universe u

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local notation "D₂" => 𝓘(ℝ,Plane)

variable {S : Slab.{u}} {Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero} {P : Phases S} {C : ℝ}

/-- The inverse of a diffeomorphism in isometric coordinates of the target. -/
theorem isometric_chart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (d : E ≃ₘ[ℝ] F) (ι : F ≃ₗᵢ[ℝ] E) :
    ∃ c : E ≃ₘ[ℝ] E, (∀ x, d (c x) = ι.symm x) ∧
      ∀ x v, ‖fderiv ℝ d (c x) (fderiv ℝ c x v)‖ = ‖v‖ := by
  let c : E ≃ₘ[ℝ] E := (ι.symm.toContinuousLinearEquiv.toDiffeomorph).trans d.symm
  have hc (x : E) : d (c x) = ι.symm x := d.apply_symm_apply _
  refine ⟨c,hc,fun x v => ?_⟩
  have hd : DifferentiableAt ℝ d (c x) := d.contMDiff.contDiff.differentiable (by simp) _
  have hv : DifferentiableAt ℝ c x := c.contMDiff.contDiff.differentiable (by simp) _
  have h : fderiv ℝ (fun y => d (c y)) x = (fderiv ℝ d (c x)).comp (fderiv ℝ c x) :=
    fderiv_comp x hd hv
  have h' : fderiv ℝ (fun y => d (c y)) x = (ι.symm.toContinuousLinearEquiv : E →L[ℝ] F) := by
    rw [funext hc]
    exact ι.symm.toContinuousLinearEquiv.fderiv
  have H := DFunLike.congr_fun (h.symm.trans h') v
  exact (congrArg norm H).trans (ι.symm.norm_map v)

/-- The inverse of the chart `(u, d_ω u)` at the time t, in a round orthonormal basis. Its first
coordinate is the level, and its comparison constant is C. -/
theorem exists_chart (hC : Terminal.ChartComparison (P.inLabels Ψ) C) (t : S.J) (σ : Sign)
    (θ : Sphere) : ∃ e : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf t, (∀ x, P.u σ (S.j t (e x),θ) = x 0) ∧
      ∀ x, SpatialCap.Comparable C (inducedField S₃ S₃ e (S.h t) x) := by
  obtain ⟨d,hd⟩ := hC.diffeomorphic σ t t.property θ
  let b : Optical.NormalizedPhase.AngularBasis θ :=
    (stdOrthonormalBasis ℝ (Angular.planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))
  obtain ⟨c,hc,hn⟩ := isometric_chart d (Optical.NormalizedPhase.labelIso b)
  refine ⟨c.trans (S.labels Ψ t),fun x => ?_,fun x v => ?_⟩
  · have h₁ : P.u σ (S.j t (S.labels Ψ t (c x)),θ) = (d (c x)).fst := by
      rw [hd]
      rfl
    refine h₁.trans ?_
    rw [hc,← Optical.NormalizedPhase.labelIso_zero b]
    exact congrArg (fun y : Space => y 0) ((Optical.NormalizedPhase.labelIso b).apply_symm_apply x)
  · let w : X := fderiv ℝ c x v
    have hw : mfderiv S₃ S₃ c x v = w := DFunLike.congr_fun mfderiv_eq_fderiv v
    have h : mfderiv S₃ S₃ (c.trans (S.labels Ψ t)) x =
        (mfderiv S₃ S₃ (S.labels Ψ t) (c x)).comp (mfderiv S₃ S₃ c x) :=
      mfderiv_comp x ((S.labels Ψ t).contMDiff.mdifferentiableAt (by simp))
        (c.contMDiff.mdifferentiableAt (by simp))
    have hg : inducedField S₃ S₃ (c.trans (S.labels Ψ t)) (S.h t) x v v =
        (S.framed Ψ).g (t,c x) w w := by
      rw [inducedField_apply,h]
      have h₂ : inducedField S₃ S₃ (S.labels Ψ t) (S.h t) (c x) (mfderiv S₃ S₃ c x v)
          (mfderiv S₃ S₃ c x v) = (S.framed Ψ).leafMetric t (c x) w w := by
        rw [S.framed_metric Ψ t,hw]
      exact h₂
    have H := hC.compared σ t t.property θ (c x) w
    rw [← hd,hn] at H
    exact ⟨H.1.trans hg.ge,hg.le.trans H.2⟩

/-- The coordinate planes of a chart whose first coordinate is the level are the sections. -/
theorem plane_level {t : S.J} {σ : Sign} {θ : Sphere} (e : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf t)
    (he : ∀ x, P.u σ (S.j t (e x),θ) = x 0) (v : ℝ) :
    range (S.j t ∘ ChartData.plane e v) = {p | S.t p = t ∧ P.u σ (p,θ) = v} := by
  have hs (z : ℝ × Plane) : (split z : X) 0 = z.1 :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) 0 z.1 z.2.ofLp
  ext p
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨(ChartData.plane e v w).property,(he _).trans (hs _)⟩
  · rintro ⟨hp,hv⟩
    obtain ⟨x,hx⟩ := e.surjective ⟨p,hp⟩
    obtain ⟨⟨a,w⟩,hw⟩ := split.surjective x
    have hj : S.j t (e x) = p := congrArg Subtype.val hx
    have ha : a = v := by
      have h := he x
      rw [hj,hv,← hw,hs] at h
      exact h.symm
    refine ⟨w,?_⟩
    change S.j t (e (split (v,w))) = p
    rw [← ha,hw,hj]

/-- The induced area of the section of a level is the area of the coordinate plane. -/
theorem sectionArea_plane {t : S.J} {σ : Sign} {θ : Sphere} (e : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf t)
    (he : ∀ x, P.u σ (S.j t (e x),θ) = x 0) (v : ℝ) :
    (P.signed σ θ).sectionArea t v =
      (ChartData.area (S.riemannian t) e v).map (S.j t) := by
  let h := P.signed σ θ
  letI := (h.null.embedded t (-σ * v)).charted
  letI := (h.null.embedded t (-σ * v)).manifold
  have hj : ContMDiff S₃ A₄ ∞ (S.j t) := S.maximal.slab.smooth t
  have hp : ContMDiff D₂ S₃ ∞ (ChartData.plane e v) := ChartData.plane_smooth e v
  have hk : ContMDiff D₂ A₄ ∞ (S.j t ∘ ChartData.plane e v) := hj.comp hp
  have hd (x : Plane) : mfderiv D₂ A₄ (S.j t ∘ ChartData.plane e v) x =
      (mfderiv S₃ A₄ (S.j t) (ChartData.plane e v x)).comp
        (mfderiv D₂ S₃ (ChartData.plane e v) x) :=
    mfderiv_comp x (hj.mdifferentiable (by simp) _) (hp.mdifferentiable (by simp) _)
  have hf : inducedField D₂ A₄ (S.j t ∘ ChartData.plane e v) S.g =
      inducedField D₂ S₃ (ChartData.plane e v) (S.h t) := by
    funext x
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    rw [inducedField_apply,hd]
    rfl
  have hR := ChartData.plane_spatial (S.riemannian t) e v
  have hR' : IsRiemannian D₂ (inducedField D₂ A₄ (S.j t ∘ ChartData.plane e v) S.g) := hf ▸ hR
  have hi : Topology.IsEmbedding (S.j t ∘ ChartData.plane e v) := by
    have hs : Topology.IsEmbedding (fun w : Plane => (v,w)) :=
      Topology.IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ => rfl) continuous_snd
        (Continuous.prodMk_right v)
    exact Topology.IsEmbedding.subtypeVal.comp
      ((e.toHomeomorph.isEmbedding.comp split.toHomeomorph.isEmbedding).comp hs)
  have hn (x : Plane) : Function.Injective (mfderiv D₂ A₄ (S.j t ∘ ChartData.plane e v) x) := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    by_contra hc
    have hq := hR'.positive x w hc
    rw [inducedField_apply,hw,map_zero] at hq
    exact lt_irrefl _ hq
  have hr : range (h.null.sectionInclusion t (-σ * v)) = range (S.j t ∘ ChartData.plane e v) := by
    rw [plane_level e he,h.null.section_range]
    ext p
    exact and_congr_right fun _ => (Set.ext_iff.mp (h.level v) p).symm
  refine (h.null.sectionMeasure_eq t (-σ * v)).trans ?_
  refine (Coarea.area_same_range (h.null.section_smooth t _) hk (h.null.section_embedding t _) hi
    (h.null.section_injective t _) hn hr (h.null.section_metric t _) hR').trans ?_
  rw [Coarea.volume_congr hR' hR hf]
  exact (Measure.map_map measurable_subtype_coe hp.continuous.measurable).symm

end Curvature.LowReference.TimeWindow
