import Curvature.Wave.Normal.TestTools

/-!
# Smooth waves as distributions

For `st:fd160-1:path-unique` and `st:fd149-1:agreement`. On an open subset of the open strip the
partial derivatives and the wave operator of the distribution of a smooth function are the
distributions of its classical partial derivatives and of its classical wave operator.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology
noncomputable section

namespace Curvature.Wave.Normal

open Restart.Completed (mulDist mulDist_ofFunction ofFunction ofFunction_apply weakDeriv_iff)

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Opens E} {μ : Measure E}
  {f g : E → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem locally_congr (h : ∀ x ∈ O, f x = g x) (hf : LocallyIntegrableOn f O μ) :
    LocallyIntegrableOn g O μ := fun x hx => by
  obtain ⟨U,hU,hi⟩ := hf x hx
  refine ⟨U ∩ O,inter_mem hU self_mem_nhdsWithin,?_⟩
  refine (hi.mono_set inter_subset_left).congr ?_
  have hs : ∀ᵐ y ∂μ.restrict (U ∩ O), y ∈ (O : Set E) :=
    ae_mono (Measure.restrict_mono_set μ inter_subset_right)
      (ae_restrict_mem O.isOpen.measurableSet)
  filter_upwards [hs] with y hy using h y hy

theorem ofFunction_congr (h : ∀ x ∈ O, f x = g x) (hf : LocallyIntegrableOn f O μ) :
    ofFunction μ O f = ofFunction μ O g := by
  ext ψ
  rw [ofFunction_apply hf,ofFunction_apply (locally_congr h hf)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ O
  · exact congrArg (ψ x • ·) (h x hx)
  · change ψ x • f x = ψ x • g x
    rw [test_off ψ hx,zero_smul,zero_smul]

theorem ofFunction_sum [LocallyCompactSpace E] {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) O μ) :
    ofFunction μ O (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ofFunction μ O (f i) := by
  ext ψ
  have h : LocallyIntegrableOn (fun x => ∑ i ∈ s, f i x) O μ := by
    refine (locallyIntegrableOn_iff O.isOpen.isLocallyClosed).mpr fun K hK hc => ?_
    exact integrable_finsetSum s fun i hi => (hf i hi).integrableOn_compact_subset hK hc
  rw [ofFunction_apply h,_root_.sum_apply]
  simp only [Finset.smul_sum]
  rw [integral_finsetSum s fun i hi => Sobolev.integrable_test_smul (hf i hi) ψ]
  exact Finset.sum_congr rfl fun i hi => (ofFunction_apply (hf i hi) ψ).symm

theorem ofFunction_sub (hf : LocallyIntegrableOn f O μ) (hg : LocallyIntegrableOn g O μ) :
    ofFunction μ O (fun x => f x - g x) = ofFunction μ O f - ofFunction μ O g := by
  ext ψ
  have h : LocallyIntegrableOn (fun x => f x - g x) O μ := hf.sub hg
  change _ = ofFunction μ O f ψ - ofFunction μ O g ψ
  rw [ofFunction_apply h,ofFunction_apply hf,ofFunction_apply hg]
  simp only [smul_sub]
  exact integral_sub (Sobolev.integrable_test_smul hf ψ) (Sobolev.integrable_test_smul hg ψ)

theorem smooth_locally (hf : ContDiffOn ℝ ∞ f O) [IsLocallyFiniteMeasure μ] [BorelSpace E]
    [SecondCountableTopologyEither E F] : LocallyIntegrableOn f O μ :=
  hf.continuousOn.locallyIntegrableOn O.isOpen.measurableSet

end General

instance point_haar : (volume : Measure (Point 3)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (Eucl 3))).IsAddHaarMeasure

namespace NormalMetric

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) {O : Opens (Point 3)}
  (hO : (O : Set (Point 3)) ⊆ Ioo a b ×ˢ univ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : Point 3 → F} (hu : ContDiffOn ℝ ∞ u O)
include N hO hu

omit N hO in
theorem interior_smooth : ContDiffOn ℝ ∞ u (part a b (O : Set (Point 3))) :=
  hu.mono inter_subset_right

theorem smooth_time_on : ContDiffOn ℝ ∞ (timeD a b u) O :=
  (smooth_timeD N.lt O.isOpen (interior_smooth hu)).mono fun _ hp => ⟨sub_strip hO hp,hp⟩

theorem smooth_dx_on (i : Fin 3) : ContDiffOn ℝ ∞ (dx u i) O :=
  (smooth_dx N.lt O.isOpen (interior_smooth hu) i).mono fun _ hp => ⟨sub_strip hO hp,hp⟩

theorem smooth_wave_on : ContDiffOn ℝ ∞ (N.wave u) O :=
  (N.smooth_wave O.isOpen (interior_smooth hu)).mono fun _ hp => ⟨sub_strip hO hp,hp⟩

omit N hO in
theorem interior_differentiable {p : Point 3} (hp : p ∈ O) : DifferentiableAt ℝ u p :=
  (hu.contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp)

omit N hO in
theorem weak_partial (v : Point 3) : (∂_{v} (ofFunction volume O u) : 𝓓'(O, F)) =
    ofFunction volume O fun p => fderiv ℝ u p v :=
  (weakDeriv_iff (smooth_locally hu) (smooth_locally
    ((hu.fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const)) v).mp
    (Sobolev.hasWeakDeriv_of_contDiffOn (hu.of_le (by simp)) v)

omit N in
theorem weak_time : (∂_{direction (d := 3) 0} (ofFunction volume O u) : 𝓓'(O, F)) =
    ofFunction volume O (timeD a b u) := by
  rw [weak_partial hu]
  exact ofFunction_congr
    (fun p hp => (interior_timeD hO hp (interior_differentiable hu hp)).symm) (smooth_locally
      ((hu.fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const))

omit N in
theorem weak_dx (i : Fin 3) : (∂_{direction (d := 3) i.succ} (ofFunction volume O u) : 𝓓'(O, F)) =
    ofFunction volume O (dx u i) := by
  rw [weak_partial hu]
  exact ofFunction_congr
    (fun p hp => (interior_dx hO hp (interior_differentiable hu hp) i).symm) (smooth_locally
      ((hu.fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const))

/-- The distributional wave operator of a smooth function is the classical one. -/
theorem box_ofFunction : N.box hO (ofFunction volume O u) = ofFunction volume O (N.wave u) := by
  have ht := N.smooth_time_on hO hu
  have hx := N.smooth_dx_on hO hu
  have sμ : ContDiffOn ℝ ∞ (fun p => N.μ p • timeD a b u p) O := (N.smooth_μ' hO).smul ht
  have sh (i j : Fin 3) : ContDiffOn ℝ ∞ (fun p => N.h p i j • dx u j p) O :=
    (N.smooth_h' hO i j).smul (hx j)
  have ss (i : Fin 3) : ContDiffOn ℝ ∞ (fun p => ∑ j, N.h p i j • dx u j p) O :=
    ContDiffOn.sum fun j _ => sh i j
  have hd : (N.metricOn hO).divergence (ofFunction volume O u) =
      ofFunction volume O (N.flow u) := by
    rw [N.divergence_eq hO,weak_time hO hu,mulDist_ofFunction _ (smooth_locally ht)
      (smooth_locally sμ),weak_time hO sμ]
    have he (i : Fin 3) : (∂_{direction (d := 3) i.succ} (∑ j : Fin 3, mulDist (N.smooth_h' hO i j)
        (∂_{direction (d := 3) j.succ} (ofFunction volume O u) : 𝓓'(O, F)) : 𝓓'(O, F)) :
          𝓓'(O, F)) = ofFunction volume O (dx (fun p => ∑ j, N.h p i j • dx u j p) i) := by
      rw [← weak_dx hO (ss i),ofFunction_sum _ fun j _ => smooth_locally (sh i j)]
      refine congrArg (fun T : 𝓓'(O, F) => (∂_{direction (d := 3) i.succ} T : 𝓓'(O, F)))
        (Finset.sum_congr rfl fun j _ => ?_)
      rw [weak_dx hO hu,mulDist_ofFunction _ (smooth_locally (hx j)) (smooth_locally (sh i j))]
    rw [Finset.sum_congr rfl fun i _ => he i,← ofFunction_sum _ fun i _ =>
      smooth_locally (N.smooth_dx_on hO (ss i) i),neg_add_eq_sub,← ofFunction_sub
        (smooth_locally (ContDiffOn.sum fun i _ => N.smooth_dx_on hO (ss i) i))
        (smooth_locally (N.smooth_time_on hO sμ))]
    rfl
  have sf : ContDiffOn ℝ ∞ (N.flow u) O := (N.smooth_flow O.isOpen (interior_smooth hu)).mono
    fun _ hp => ⟨sub_strip hO hp,hp⟩
  change mulDist _ ((N.metricOn hO).divergence _) = _
  have hc : ∀ p ∈ O, (CoordinateMetric.ρ (d := 3) (N.metric p))⁻¹ • N.flow u p = N.wave u p :=
    fun p hp => by
      rw [N.metric_density (sub_strip hO hp)]
      rfl
  have sw : ContDiffOn ℝ ∞
      (fun p => (CoordinateMetric.ρ (d := 3) (N.metric p))⁻¹ • N.flow u p) O :=
    (N.smooth_wave_on hO hu).congr hc
  rw [hd,mulDist_ofFunction _ (smooth_locally sf) (smooth_locally sw)]
  exact ofFunction_congr hc (smooth_locally sw)

end NormalMetric
end Curvature.Wave.Normal
