import Curvature.Strategy.Provisional.WaveFlux.Region

/-!
# The level measure of a signed region

For `st:fd152-2:wave-flux`. The measure `n dt dA_t` of the level `w = c` on the labelled strip is
the face measure of the optical region under the inclusion in `ℝ × ℝ³`, for every real `c`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.WaveFlux

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open ProductSlab (Window)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {c : Extension.Classical.Choices} {A₀ : Extension.Classical.Setup c} {p : Parameters A₀}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d Λ : ℝ} {z : Sizes}
    (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ)
    (W : Window S) (σ : Sign) (θ : Sphere) (a : ℝ)

/-- The level measure of the strip is the restricted measure of the level on the whole product. -/
theorem level_into (G : Geometry S d) : (G.labelled.level W σ θ a).map (G.labelled.into W) =
    (G.phases.face σ θ (σ.val*-a)).restrict {q | q.1.val ∈ Icc W.a W.b} := by
  have h := (ProductSlab.cut_etale (G.labelled.le W)).level_measure (G.phases.signed σ θ).null
    (G.labelled.null W σ θ) (ProductSlab.cut_embedding (G.labelled.le W)) (G.labelled.le W)
      (fun _ => ProductSlab.cut_mem_range (G.labelled.le W)) a
  have he : a = -σ.val*(σ.val*-a) := by
    have := Dispersive.Rays.TransportedDatum.sign_sq σ
    linear_combination (-a) * this
  refine h.trans ?_
  rw [PhasePair.face,Coarea.SignedPhase.face,← he]
  rfl

/-- The measure `n dt dA_t` of the level of the strip is the face measure of the optical region. -/
theorem level_map : (I.labelled.level W σ θ a).map incl =
    (I.optical hc σ θ).faceMeasure a W.a W.b := by
  have hm : MeasurableSet (Icc W.a W.b ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  have hi : Measurable (incl : I.times × Space → Event) := incl_continuous.measurable
  have h₁ : (I.labelled.level W σ θ a).map incl =
      (faceMeasure I.transported σ θ (-a) S).restrict (Icc W.a W.b ×ˢ univ) := by
    rw [show faceMeasure I.transported σ θ (-a) S = _ from
      (face_map I.phases I.time I.vacuum I.maximal σ θ (-a)).symm,Measure.restrict_map hi hm]
    have hj : Measurable (I.labelled.into W) :=
      (ProductSlab.cut_embedding (I.labelled.le W)).continuous.measurable
    have h := (Measure.map_map (μ := I.labelled.level W σ θ a) hi hj).symm.trans
      (congrArg (Measure.map incl) (level_into W σ θ a I.toGeometry))
    refine h.trans (congrArg (fun s => ((I.phases.face σ θ (σ.val*-a)).restrict s).map incl)
      (Set.ext fun q => ?_))
    exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
  obtain ⟨ha,hb⟩ := window_bounds W
  rw [h₁]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [← lintegral_indicator hm,lintegral_faceMeasure I.transported σ θ (-a) le_rfl
    (hf.indicator hm),(I.optical hc σ θ).lintegral_faceMeasure ha hb hf]
  let F (t : ℝ) : ℝ≥0∞ := ∫⁻ x, f (t,x) * ENNReal.ofReal (I.n (t,x))
    ∂(I.optical hc σ θ).sectionArea a t
  have h₂ (t : ℝ) : (∫⁻ x, ENNReal.ofReal (I.transported.slab.n (t,x)) *
      (Icc W.a W.b ×ˢ univ).indicator f (t,x) ∂faceArea I.transported σ θ (-a) t) =
        (Icc W.a W.b).indicator F t := by
    have hA : faceArea I.transported σ θ (-a) t = (I.optical hc σ θ).sectionArea a t := by
      rw [faceArea,neg_neg]
      exact (TransportCap.area_phase (I.transported.phase σ) (mem_univ θ) t a).symm
    rw [hA]
    by_cases ht : t ∈ Icc W.a W.b
    · rw [indicator_of_mem ht]
      refine lintegral_congr fun x => ?_
      rw [indicator_of_mem (show (t,x) ∈ Icc W.a W.b ×ˢ univ from ⟨ht,mem_univ _⟩),mul_comm]
      rfl
    · rw [indicator_of_notMem ht]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      rw [indicator_of_notMem fun h : (t,x) ∈ Icc W.a W.b ×ˢ (univ : Set Space) => ht h.1,mul_zero]
  simp only [h₂]
  rw [setLIntegral_indicator measurableSet_Icc,inter_eq_left.mpr W.sub,
    ← restrict_Ioo_eq_restrict_Icc]
  rfl

end Curvature.Strategy.Provisional.WaveFlux
