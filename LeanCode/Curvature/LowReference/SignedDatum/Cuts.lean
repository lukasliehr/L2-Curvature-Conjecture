import Curvature.LowReference.TimeWindow.TrialValues

/-!
# Measures of the fixed faces and null time cuts

For definition `st:fd180-6:datum`. The bulk uses `n dt dμ_t`, the flux through the fixed faces uses
`n dt dA_t` and the own-face norms use `dt dA_t`. The integrated norms over an empty or singleton
set of times vanish.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open Strategy (Phases Sign Slab)
open TimeWindow (face_times time_measurable)

universe u

variable {S : Slab.{u}} (Q : Phases S)

/-- The own-face measure `dt dA_t` of the level `u_σ(·,θ) = v`. -/
def ownFace (σ : Sign) (θ : Sphere) (v : ℝ) : Measure S.M :=
  ((Q.signed σ θ).face v).withDensity fun q => (ENNReal.ofReal (S.n q))⁻¹

private theorem lapse_measurable : Measurable fun q => ENNReal.ofReal (S.n q) :=
  S.n_smooth.mdifferentiable.continuous.measurable.ennreal_ofReal

/-- Over the times in I the bulk measure is `n dt dμ_t`, in the labels of the initial leaf, the flux
measure is `n dt dA_t` and the own-face measure is `dt dA_t`. -/
theorem cut_measures {G : S.M → ℝ≥0∞} (hG : Measurable G) {I : Set ℝ} (hI : MeasurableSet I) :
    ∫⁻ p in {p | S.t p ∈ I}, G p ∂S.dM = ∫⁻ r in I ∩ S.J.carrier, ∫⁻ z, G (S.X (r,z)) *
      ENNReal.ofReal (S.n (S.X (r,z))) ∂S.μ S.zero ∧
    ∀ σ θ v, ∫⁻ p in {p | S.t p ∈ I}, G p ∂(Q.signed σ θ).face v = ∫⁻ r in I ∩ S.J.carrier,
        ∫⁻ p, G p * ENNReal.ofReal (S.n p) ∂(Q.signed σ θ).sectionArea r v ∧
      ∫⁻ p in {p | S.t p ∈ I}, G p ∂ownFace Q σ θ v = ∫⁻ r in I ∩ S.J.carrier,
        ∫⁻ p, G p ∂(Q.signed σ θ).sectionArea r v := by
  have hm := time_measurable (S := S) hI
  refine ⟨?_,fun σ θ v => ⟨face_times (Q.signed σ θ) hG v hI,?_⟩⟩
  · rw [← lintegral_indicator hm,S.integral_product (hG.indicator hm),
      ← Measure.restrict_restrict hI,← lintegral_indicator hI]
    refine setLIntegral_congr_fun (measurableSet_Icc (a := (0:ℝ)) (b := S.τ)) fun r hr => ?_
    by_cases h : r ∈ I
    · rw [indicator_of_mem h]
      refine lintegral_congr fun z => ?_
      have hz : S.X (r,z) ∈ {p | S.t p ∈ I} := by rwa [mem_setOf_eq,S.t_X ⟨r,hr⟩]
      rw [indicator_of_mem hz]
    · rw [indicator_of_notMem h]
      refine (lintegral_congr fun z => ?_).trans lintegral_zero
      have hz : S.X (r,z) ∉ {p | S.t p ∈ I} := by rwa [mem_setOf_eq,S.t_X ⟨r,hr⟩]
      rw [indicator_of_notMem hz,zero_mul]
  · have hn : Measurable fun q => (ENNReal.ofReal (S.n q))⁻¹ := lapse_measurable.inv
    refine (setLIntegral_withDensity_eq_setLIntegral_mul _ hn hG hm).trans ?_
    refine (face_times (Q.signed σ θ) (hn.mul hG) v hI).trans ?_
    refine lintegral_congr fun r => lintegral_congr fun q => ?_
    have hp : ENNReal.ofReal (S.n q) ≠ 0 := (ENNReal.ofReal_pos.mpr (S.n_pos q)).ne'
    change (ENNReal.ofReal (S.n q))⁻¹ * G q * ENNReal.ofReal (S.n q) = G q
    rw [mul_right_comm,ENNReal.inv_mul_cancel hp ENNReal.ofReal_ne_top,one_mul]

/-- The integrated norms over a null set of times vanish. This applies to empty and singleton
cuts. -/
theorem null_cuts {I : Set ℝ} (hI : MeasurableSet I) (h : volume I = 0) (q : ℝ≥0∞) (f : S.M → ℝ) :
    (∀ p, S.mixed I p q f = 0) ∧ eLpNorm f q (S.dM.restrict {p | S.t p ∈ I}) = 0 ∧
    ∀ σ θ v, eLpNorm f q (((Q.signed σ θ).face v).restrict {p | S.t p ∈ I}) = 0 ∧
      eLpNorm f q ((ownFace Q σ θ v).restrict {p | S.t p ∈ I}) = 0 := by
  have h₀ : volume.restrict (I ∩ S.J.carrier) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left h)
  have hz (ν : Measure S.M) (hν : ∫⁻ _ in {p | S.t p ∈ I}, 1 ∂ν = 0) :
      eLpNorm f q (ν.restrict {p | S.t p ∈ I}) = 0 := by
    rw [Measure.measure_univ_eq_zero.mp ((lintegral_one (μ := ν.restrict _)).symm.trans hν),
      eLpNorm_measure_zero]
  have hc := cut_measures Q (G := fun _ => 1) measurable_const hI
  rw [h₀] at hc
  refine ⟨fun p => ?_,hz _ (hc.1.trans (lintegral_zero_measure _)),fun σ θ v =>
    ⟨hz _ ((hc.2 σ θ v).1.trans (lintegral_zero_measure _)),
      hz _ ((hc.2 σ θ v).2.trans (lintegral_zero_measure _))⟩⟩
  rw [Slab.mixed,Measure.restrict_eq_zero.mpr h,eLpNorm_measure_zero]

end Curvature.LowReference.Selected
