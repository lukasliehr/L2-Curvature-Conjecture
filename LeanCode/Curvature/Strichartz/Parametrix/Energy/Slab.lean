import Curvature.Strichartz.Abstract.Tests
import Curvature.Strichartz.Parametrix.Kernel

/-!
# The slices of a framed slab as an abstract setting

Used in Lemma `st:strichartz-energy-bridge:L4`. The common measurable space of all slices is the
slab itself, with the images of the leaf volumes as slice measures. The product measure is the
image of `dt dμ_t` under the pair of the time function and the identity, so no transport by
the normal flow is needed.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology

noncomputable section

namespace Curvature.Strichartz.Energy

open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "r3" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField (𝓡∂ 4) M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation (𝓡∂ 4) g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)

attribute [local instance] Atoms.FramedSlab.countable

/-- The pair of the time and the point. -/
def clockPair (p : M) : J.carrier × M := (⟨t p,h.slab.slab.values p⟩,p)

omit [SecondCountableTopology M] in
theorem clockPair_measurable : Measurable (clockPair h) :=
  (h.slab.clock_smooth.continuous.measurable.subtype_mk).prodMk measurable_id

/-- The measure `dt dμ_t` on the product of the times and the slab. -/
def clockMeasure : Measure (J.carrier × M) := (h.slab.slab.joint r3).map (clockPair h)

theorem slice_time {G : J.carrier × M → ℝ≥0∞} (s : J) :
    ∫⁻ x, G (s,x) ∂leafImage h s = ∫⁻ x, G (clockPair h x) ∂h.slab.slab.slice r3 s.val := by
  obtain ⟨-,h₁,h₂⟩ := leafImage_properties h s
  rw [← h₂]
  refine lintegral_congr_ae (h₁.mono fun x hx => ?_)
  exact congrArg (fun r => G (r,x)) (Subtype.ext hx.symm)

theorem slab_slices : Abstract.Slices J.carrier (leafImage h) (clockMeasure h) where
  interval := J.connected
  sigmaFinite s := (leafImage_properties h s).1
  measurable G hG := by
    have hm := h.slab.slab.measurable_lintegral_slice r3 (hG.comp (clockPair_measurable h))
    exact (hm.comp measurable_subtype_coe).aemeasurable.congr
      (.of_forall fun s => (slice_time h s).symm)
  tonelli G hG := by
    rw [clockMeasure,lintegral_map hG (clockPair_measurable h),
      h.slab.slab.lintegral_joint r3 (f := fun p => G (clockPair h p))
        (hG.comp (clockPair_measurable h)),
      ← Abstract.time_lintegral J.connected.measurableSet]
    exact lintegral_congr fun s => (slice_time h s).symm

variable {G : M → ℂ}

theorem clockMeasure_norm (hG : Continuous G) (p : ℝ≥0∞) :
    eLpNorm (fun z : J.carrier × M => G z.2) p (clockMeasure h) =
      eLpNorm G p (h.slab.slab.joint r3) :=
  eLpNorm_map_measure (g := fun z : J.carrier × M => G z.2)
    (hG.measurable.comp measurable_snd).aestronglyMeasurable (clockPair_measurable h).aemeasurable

/-- The norm with equal exponents in time and on the leaves. -/
theorem mixedNorm_eq (hG : Continuous G) {p : ℝ} (hp : 1 ≤ p) :
    mixedNorm h (ENNReal.ofReal p) (ENNReal.ofReal p) G =
      eLpNorm (fun z : J.carrier × M => G z.2) (ENNReal.ofReal p) (clockMeasure h) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hi := (slab_slices h).sliceNorm_integral hp (F := fun z => G z.2)
    (hG.measurable.comp measurable_snd)
  have hs (s : J) : Abstract.sliceNorm (leafImage h) (fun z => G z.2) (ENNReal.ofReal p) s =
      eLpNorm (fun x => ‖G x‖ₑ) (ENNReal.ofReal p) (h.slab.slab.slice r3 s.val) := by
    rw [Abstract.sliceNorm,(leafImage_properties h s).2.2,eLpNorm_enorm]
  simp only [hs] at hi
  rw [Abstract.time_lintegral J.connected.measurableSet fun s =>
    eLpNorm (fun x => ‖G x‖ₑ) (ENNReal.ofReal p) (h.slab.slab.slice r3 s) ^ p] at hi
  rw [mixedNorm,Atoms.FramedSlab.mixed,Atoms.FramedSlab.mixedOn,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp₀.le]
  simp only [enorm_eq_self]
  rw [hi,← ENNReal.rpow_mul,mul_one_div_cancel hp₀.ne',ENNReal.rpow_one]

/-- The lapse bound compares the spacetime norm with the norm for `dt dμ_t`. -/
theorem spaceNorm_le (hG : Continuous G) {p : ℝ} (hp : 0 < p) :
    spaceNorm h (ENNReal.ofReal p) G ≤ ENNReal.ofReal ((3/2) ^ (1/p)) *
      eLpNorm (fun z : J.carrier × M => G z.2) (ENNReal.ofReal p) (clockMeasure h) := by
  have hm : h.slab.spaceVolume ≤ ENNReal.ofReal (3/2) • h.slab.slab.joint r3 := by
    rw [h.measures.1,← withDensity_const]
    exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (h.lapse_bounds x).2)
  rw [clockMeasure_norm h hG]
  refine (eLpNorm_mono_measure G hm).trans (le_of_eq ?_)
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top,smul_eq_mul,
    ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
  rw [one_div,one_div,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le]

end Curvature.Strichartz.Energy
