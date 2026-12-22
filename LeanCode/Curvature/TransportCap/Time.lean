import Curvature.TransportCap.Data

/-!
# Restrictions in time and mixed norms

The conventions at the end of Definition `st:fm139-1:cap-data`. On a time set `I` the volume and
the face measures are restricted, that is `dt` is replaced by `dt|_I`. A mixed norm in time and in
labels has the essential supremum of the nonnegative lengths as its inner norm for `L^∞_t`, which
is zero if `I` is null. The coarea inequality is preserved by restrictions to Borel sets.
-/

open Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Sphere σ)
open Optical.AngularGeometry Optical.PhaseSlab

section Mixed

variable {Z W W' : Type*} [MeasurableSpace Z] [ENorm W] [ENorm W']
    {ζ : Measure Z} {I : Set ℝ} {q r : ℝ≥0∞}

/-- The mixed norm `L^q_z L^r_t` of a field in the labels `z`, over the times in `I`. -/
def mixed (ζ : Measure Z) (I : Set ℝ) (q r : ℝ≥0∞) (H : ℝ × Z → W) : ℝ≥0∞ :=
  eLpNorm (fun z => eLpNorm (fun t => H (t,z)) r (volume.restrict I)) q ζ

/-- The inner norm in `L^∞_t` is the essential supremum of the lengths. -/
theorem mixed_top (H : ℝ × Z → W) : mixed ζ I q ⊤ H =
    eLpNorm (fun z => essSup (fun t => ‖H (t,z)‖ₑ) (volume.restrict I)) q ζ := by
  simp only [mixed,eLpNorm_exponent_top,eLpNormEssSup]

/-- Over a null set of times every mixed norm is zero. -/
theorem mixed_null (hI : volume I = 0) (H : ℝ × Z → W) : mixed ζ I q r H = 0 := by
  simp only [mixed,Measure.restrict_eq_zero.mpr hI,eLpNorm_measure_zero]
  exact eLpNorm_zero

/-- The essential supremum of lengths over a null set of times is zero. -/
theorem sup_null (hI : volume I = 0) (f : ℝ → ℝ≥0∞) : essSup f (volume.restrict I) = 0 := by
  rw [Measure.restrict_eq_zero.mpr hI]
  exact essSup_measure_zero

theorem mixed_mono {H : ℝ × Z → W} {H' : ℝ × Z → W'} (h : ∀ x, ‖H x‖ₑ ≤ ‖H' x‖ₑ) :
    mixed ζ I q r H ≤ mixed ζ I q r H' :=
  eLpNorm_mono_enorm fun z => by
    rw [enorm_eq_self,enorm_eq_self]
    exact eLpNorm_mono_enorm fun t => h (t,z)

/-- A mixed norm depends only on the lengths at the times in `I`. -/
theorem mixed_congr {H : ℝ × Z → W} {H' : ℝ × Z → W'} (hI : MeasurableSet I)
    (h : ∀ t ∈ I, ∀ z, ‖H (t,z)‖ₑ = ‖H' (t,z)‖ₑ) : mixed ζ I q r H = mixed ζ I q r H' :=
  eLpNorm_congr_enorm_ae (.of_forall fun z => by
    rw [enorm_eq_self,enorm_eq_self]
    exact eLpNorm_congr_enorm_ae ((ae_restrict_mem hI).mono fun t ht => h t ht z))

theorem mixed_subset {W : Type*} [TopologicalSpace W] [ContinuousENorm W] {I' : Set ℝ}
    (h : I ⊆ I') (H : ℝ × Z → W) : mixed ζ I q r H ≤ mixed ζ I' q r H :=
  eLpNorm_mono_enorm fun z => by
    rw [enorm_eq_self,enorm_eq_self]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ h)

end Mixed

/-- The coarea inequality holds on every Borel restriction of the base. -/
theorem Faces.restrict {X : Type*} [MeasurableSpace X] {A B : Set X} {o : Operator A}
    {V : Measure X} {face : ℝ → Sphere → Measure X} (h : Faces o V face) (hB : MeasurableSet B) :
    Faces o (V.restrict B) fun s θ => (face s θ).restrict B where
  null := le_antisymm ((Measure.restrict_apply_le _ _).trans_eq h.null) zero_le
  coarea θ hθ f hf := by
    simp only [← lintegral_indicator hB]
    exact h.coarea θ hθ _ (hf.indicator hB)
  level θ hθ s := ae_restrict_of_ae (h.level θ hθ s)

namespace Family

variable {S : ℝ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E] (d : Family S E M) (I : Set ℝ)

/-- The spacetime volume with `dt|_I`. -/
def dVOn : Measure (ℝ × M) := d.dV.restrict (I ×ˢ univ)

/-- The measure `dt|_I dA_t` on a face. -/
def faceOn (s : ℝ) (θ : Sphere) : Measure (ℝ × M) := (d.face s θ).restrict (I ×ˢ univ)

variable {I} {f : ℝ × M → ℝ≥0∞}

private theorem slice_indicator (hI : MeasurableSet I) {g h : ℝ → ℝ≥0∞} (h₁ : ∀ t ∈ I, h t = g t)
    (h₂ : ∀ t ∉ I, h t = 0) : ∫⁻ t in Icc 0 S, h t = ∫⁻ t in I ∩ Icc 0 S, g t := by
  rw [← Measure.restrict_restrict hI,← lintegral_indicator hI]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht,h₁ t ht]
  · rw [indicator_of_notMem ht,h₂ t ht]

theorem lintegral_dVOn (hI : MeasurableSet I) (hf : Measurable f) : ∫⁻ p, f p ∂d.dVOn I =
    ∫⁻ t in I ∩ Icc 0 S, ∫⁻ x, ENNReal.ofReal (d.slab.n (t,x)) * f (t,x)
      ∂sliceVolume d.slab t := by
  have hB : MeasurableSet (I ×ˢ (univ : Set M)) := hI.prod .univ
  rw [dVOn,← lintegral_indicator hB,Family.dV,lintegral_slabVolume _ (hf.indicator hB)]
  refine slice_indicator hI (fun t ht => lintegral_congr fun x => ?_) fun t ht =>
    (lintegral_congr fun x => ?_).trans lintegral_zero
  · rw [indicator_of_mem (mk_mem_prod ht (mem_univ x))]
  · rw [indicator_of_notMem fun h => ht h.1,mul_zero]

theorem lintegral_faceOn (hI : MeasurableSet I) (hf : Measurable f) (s : ℝ) (θ : Sphere) :
    ∫⁻ p, f p ∂d.faceOn I s θ =
      ∫⁻ t in I ∩ Icc 0 S, ∫⁻ x, f (t,x) ∂area d.slab (d.phase θ) t s := by
  have hB : MeasurableSet (I ×ˢ (univ : Set M)) := hI.prod .univ
  rw [faceOn,← lintegral_indicator hB,Family.face,lintegral_face (d.regular θ) (hf.indicator hB)]
  refine slice_indicator hI (fun t ht => lintegral_congr fun x => ?_) fun t ht =>
    (lintegral_congr fun x => ?_).trans lintegral_zero
  · rw [indicator_of_mem (mk_mem_prod ht (mem_univ x))]
  · rw [indicator_of_notMem fun h => ht h.1]

end Family

end Curvature.TransportCap
