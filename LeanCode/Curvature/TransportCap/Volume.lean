import Curvature.Optical.PhaseSlab.Faces

/-!
# The slab measure is σ-finite

For Step 2 of Lemma `st:a17-transport-cap:coarea`. A countable family of charts covers the slices.
In each chart the volume has a continuous density, so that the parts where the time, the
coordinates and the density are bounded have finite measure and cover the slab.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E] (D : NormalSlab J E M)

/-- The part of a chart with bounded time, coordinates and density. -/
private def bounded (χ : OpenPartialHomeomorph M E) (m : ℕ) : Set (ℝ × M) :=
  (J.carrier ×ˢ χ.source) ∩ (fun p => (p.1,χ p.2,D.n p * density D χ (p.1,χ p.2))) ⁻¹'
    (Icc (-(m:ℝ)) m ×ˢ Metric.closedBall 0 m ×ˢ Iic (m:ℝ))

private theorem bounded_measurable {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (m : ℕ) : MeasurableSet (bounded D χ m) := by
  have hc : ContinuousOn (fun p : ℝ × M => (p.1,χ p.2)) (J.carrier ×ˢ χ.source) :=
    continuousOn_fst.prodMk (χ.continuousOn.comp continuousOn_snd fun p hp => hp.2)
  refine measurableSet_on (continuousOn_fst.prodMk ((χ.continuousOn.comp continuousOn_snd
    fun p hp => hp.2).prodMk (ContinuousOn.mul ((smooth_continuousOn D.smooth_lapse).mono
      fun p hp => ⟨hp.1,mem_univ _⟩) ((density_continuousOn D hχ).comp hc
        fun p hp => ⟨hp.1,χ.map_source hp.2⟩))))
    ((carrier_measurable J).prod χ.open_source.measurableSet) ?_
  exact measurableSet_Icc.prod (Metric.isClosed_closedBall.measurableSet.prod measurableSet_Iic)

private theorem bounded_finite {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (m : ℕ) : slabVolume D (bounded D χ m) < ⊤ := by
  have hB := bounded_measurable D hχ m
  let B : Set E := Metric.closedBall 0 m
  let I : Set ℝ := Icc (-(m:ℝ)) m
  have hle (t : ℝ) (ht : t ∈ J.carrier) :
      ∫⁻ x, ENNReal.ofReal (D.n (t,x)) * (bounded D χ m).indicator 1 (t,x) ∂sliceVolume D t ≤
        I.indicator (fun _ => ENNReal.ofReal m * volume B) t := by
    have hn : Measurable fun x =>
        ENNReal.ofReal (D.n (t,x)) * (bounded D χ m).indicator 1 (t,x) := by
      have h₁ : (fun x => ENNReal.ofReal (D.n (t,x)) * (bounded D χ m).indicator 1 (t,x)) =
          fun x => lapseExt D (t,x) * (bounded D χ m).indicator 1 (t,x) := funext fun x => by
        rw [lapseExt,indicator_of_mem (show (t,x) ∈ space J M from ⟨ht,mem_univ _⟩)]
      rw [h₁]
      exact ((lapseExt_measurable D).mul (measurable_one.indicator hB)).comp measurable_prodMk_left
    have hs : Function.support (fun x => ENNReal.ofReal (D.n (t,x)) *
        (bounded D χ m).indicator 1 (t,x)) ⊆ χ.source := fun x hx => by
      by_contra h
      refine hx ?_
      change ENNReal.ofReal (D.n (t,x)) * (bounded D χ m).indicator 1 (t,x) = 0
      rw [indicator_of_notMem fun hb => h hb.1.2,mul_zero]
    rw [lintegral_sliceVolume D hχ ht hn hs]
    by_cases hI : t ∈ I
    · rw [indicator_of_mem hI,← setLIntegral_const]
      refine (setLIntegral_mono' χ.open_target.measurableSet (g := B.indicator
        fun _ => ENNReal.ofReal m) fun y hy => ?_).trans ((setLIntegral_le_lintegral _ _).trans_eq
          (lintegral_indicator Metric.isClosed_closedBall.measurableSet _))
      by_cases hb : (t,χ.symm y) ∈ bounded D χ m
      · have h₂ := hb.2
        simp only [mem_preimage,χ.right_inv hy] at h₂
        rw [indicator_of_mem hb,Pi.one_apply,mul_one,indicator_of_mem h₂.2.1,
          ← ENNReal.ofReal_mul (D.positive t ht _).le]
        exact ENNReal.ofReal_le_ofReal h₂.2.2
      · rw [indicator_of_notMem hb,mul_zero,zero_mul]
        exact zero_le
    · rw [indicator_of_notMem hI]
      refine le_of_eq ((lintegral_congr fun y => ?_).trans lintegral_zero)
      rw [indicator_of_notMem fun hb => hI hb.2.1,mul_zero,zero_mul]
  rw [← lintegral_indicator_one hB,lintegral_slabVolume D (measurable_one.indicator hB)]
  refine (setLIntegral_mono' (carrier_measurable J) hle).trans_lt
    ((setLIntegral_le_lintegral _ _).trans_lt ?_)
  rw [lintegral_indicator measurableSet_Icc,setLIntegral_const]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    Metric.isBounded_closedBall.measure_lt_top) ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- The slab measure `dV = n dt dμ_t` is σ-finite. -/
theorem volume_sigmaFinite : SigmaFinite (slabVolume D) := by
  obtain ⟨S,hS,hU⟩ := TopologicalSpace.countable_cover_nhds
    fun x : M => (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  refine Measure.sigmaFinite_of_countable (S := insert (space J M)ᶜ
    (⋃ x ∈ S, range fun m => bounded D (chartAt E x) m)) ((hS.biUnion fun x _ =>
      countable_range _).insert _) ?_ ?_
  · rintro B (rfl | hB)
    · rw [slabVolume_eq]
      exact ((withDensity_absolutelyContinuous _ _) (flatVolume_compl D)).trans_lt
        ENNReal.zero_lt_top
    · obtain ⟨x,-,m,rfl⟩ := mem_iUnion₂.mp hB
      exact bounded_finite D (chart_mem_maximalAtlas x) m
  · refine eq_univ_of_forall fun p => ?_
    by_cases hp : p.1 ∈ J.carrier
    · have h₁ : p.2 ∈ ⋃ x ∈ S, (chartAt E x).source := hU.symm ▸ mem_univ p.2
      obtain ⟨x,hx,hs⟩ := mem_iUnion₂.mp h₁
      obtain ⟨m,hm⟩ := exists_nat_ge (max |p.1| (max ‖chartAt E x p.2‖
        (D.n p * density D (chartAt E x) (p.1,chartAt E x p.2))))
      refine ⟨bounded D (chartAt E x) m,mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨x,hx,m,rfl⟩),
        ⟨hp,hs⟩,abs_le.mp ((le_max_left _ _).trans hm),?_,?_⟩
      · exact mem_closedBall_zero_iff.mpr
          (((le_max_left _ _).trans (le_max_right _ _)).trans hm)
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hm
    · exact ⟨_,mem_insert _ _,fun h => hp h.1⟩

end Curvature.TransportCap
