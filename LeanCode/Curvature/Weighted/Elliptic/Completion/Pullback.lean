import Curvature.Weighted.Elliptic.Completion.Uniform
import Curvature.Green.LogLapse.Chart.Sobolev
import Curvature.Elliptic.DifferenceQuotient.Limit
import Curvature.Sobolev.Three

/-!
# Returning a supported approximation to the energy space

For Lemma 16.8, the support of each smooth approximation is compact
inside a single chart. Compare differences of two tests first. The
resulting Cauchy sequence has a limit in the energy space, whose
value is identified in L⁶ using the same chart.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Weighted.Elliptic.Completion
open Green (covectorLength)
open Harmonic (volumeMeasure)
open Hilbert
open Hilbert.ManifoldEnergy (SobolevBound Space tests)
open Sobolev (classicalGradient)
open Curvature.Elliptic.DifferenceQuotient (size_diff_tendsto)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {c : OpenPartialHomeomorph M X} {Λ S : ℝ} (h : SobolevBound hg S)
    (hc : c ∈ maximalAtlas I ∞ M) (hΛ : Green.Comparison g c c.source Λ)

omit [T2Space M] in
include hc hΛ in
theorem value_bound {u : M → ℝ} {v : X → ℝ} (hu : Function.support u ⊆ c.source)
    (he : EqOn (u ∘ c.symm) v c.target) :
    eLpNorm u 6 (volumeMeasure hg) ≤ ENNReal.ofReal (Λ ^ (1/4:ℝ)) * eLpNorm v 6 volume := by
  have hh := (hΛ.scalar hg hc c.open_source.measurableSet.nullMeasurableSet u 6).1
  rw [eLpNorm_restrict_eq_of_support_subset hu,c.image_source_eq_target,
    show 3 / (2 * (6:ℝ≥0∞).toReal) = 1/4 by norm_num,
    eLpNorm_congr_ae ((ae_restrict_mem (μ := volume) c.open_target.measurableSet).mono fun _ hy => he hy)] at hh
  exact hh.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
include hc in
theorem lift_test {v : X → ℝ} (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (hs : tsupport v ⊆ c.target) :
    ∃ t : tests M, tsupport t.val ⊆ c.source ∧ EqOn (t.val ∘ c.symm) v c.target := by
  obtain ⟨hd,hk',ht⟩ := Green.LogLapse.extend_chart c (contMDiffOn_of_mem_maximalAtlas hc)
    hv.contMDiff hk hs
  refine ⟨⟨_,hd,hk'⟩,ht.trans (image_subset_iff.mpr fun _ hy => c.map_target (hs hy)),?_⟩
  intro y hy
  change c.source.indicator (v ∘ c) (c.symm y) = v y
  rw [indicator_of_mem (c.map_target hy),Function.comp_apply,c.right_inv hy]

omit [T2Space M] in
include hc hΛ in
theorem test_bound (t : tests M) {v : X → ℝ} (hs : tsupport t.val ⊆ c.source)
    (he : EqOn (t.val ∘ c.symm) v c.target) :
    eLpNorm (covectorLength g (mvfderiv I t.val)) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal (Λ ^ (5/4:ℝ)) * eLpNorm (classicalGradient v) 2 volume := by
  have ht : Function.support (covectorLength g (mvfderiv I t.val)) ⊆ c.source := by
    refine Function.support_subset_iff'.mpr fun x hx => ?_
    have h₀ := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)
    have hz : mvfderiv I t.val x = 0 :=
      (h₀.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))).trans (mvfderiv_const («I» := I) (0:ℝ))
    simp [covectorLength,hz]
  have ha : Green.entries c (mvfderiv I t.val) =ᵐ[volume.restrict c.target]
      classicalGradient v := by
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with y hy
    exact (Green.LogLapse.gradient_entries hc t.property.1 hy
      ((c.open_target.eventually_mem hy).mono fun _ hz => (he hz).symm)).symm
  have hh := (hΛ.covector_l2 hg hc c.open_source.measurableSet.nullMeasurableSet
    (mvfderiv I t.val)).1
  rw [eLpNorm_restrict_eq_of_support_subset ht,c.image_source_eq_target,eLpNorm_congr_ae ha] at hh
  exact hh.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

include hc hΛ in
theorem norm_bound (t : tests M) {v : X → ℝ} (hs : tsupport t.val ⊆ c.source)
    (he : EqOn (t.val ∘ c.symm) v c.target) (hm : MemLp (classicalGradient v) 2 volume) :
    ‖Green.Energy.test h t‖ ≤ Λ ^ (5/4:ℝ) *
      Curvature.Elliptic.DifferenceQuotient.size (classicalGradient v) volume := by
  have ha : covectorLength g (Hilbert.ManifoldEnergy.covector (Green.Energy.test h t))
      =ᵐ[volumeMeasure hg] covectorLength g (mvfderiv I t.val) := by
    filter_upwards [Green.Energy.test_covector h t] with x hx using by simp [covectorLength,hx]
  have hp := hΛ.positive
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.2.ne)
    (test_bound (hg := hg) hc hΛ t hs he)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
  rw [Green.Energy.norm_eq,eLpNorm_congr_ae ha]
  exact hh

include hc hΛ in
theorem supported_limit {u : M → ℝ} (hu : MemLp u 6 (volumeMeasure hg))
    (hs : Function.support u ⊆ c.source)
    {z : X → ℝ} (he : EqOn (u ∘ c.symm) z c.target)
    {D : X → X} (hd : MemLp D 2 volume)
    {v : ℕ → X → ℝ} (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hk : ∀ n, HasCompactSupport (v n))
    (ht : ∀ n, tsupport (v n) ⊆ c.target)
    (hl : Tendsto (fun n => eLpNorm (v n-z) 6 volume +
      eLpNorm (classicalGradient (v n) - D) 2 volume) atTop (𝓝 0)) :
    ∃ b : Space h, ⇑b.value =ᵐ[volumeMeasure hg] u := by
  choose t ht' he' using fun n => lift_test hc (hv n) (hk n) (ht n)
  have hcauchy : CauchySeq (fun n => Green.Energy.test h (t n)) := by
    have hD (n) := Sobolev.classicalGradient_memLp ((hv n).of_le (by simp)) (hk n) 2
    have ha := size_diff_tendsto hD hd (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hl (fun _ => zero_le) fun _ => le_add_self)
    have hb := ha.const_mul (Λ ^ (5/4:ℝ))
    rw [mul_zero] at hb
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => dist_nonneg) (fun ij => ?_)
    change dist (Green.Energy.test h (t ij.1)) (Green.Energy.test h (t ij.2)) ≤ _
    rw [dist_eq_norm,← map_sub,← Sobolev.classicalGradient_sub (hv _) (hv _)]
    refine norm_bound h hc hΛ _ ((tsupport_sub _ _).trans
      (union_subset (ht' ij.1) (ht' ij.2))) (fun _ hy => ?_) ?_
    · exact congrArg₂ (· - ·) (he' ij.1 hy) (he' ij.2 hy)
    · rw [Sobolev.classicalGradient_sub (hv _) (hv _)]
      exact (hD _).sub (hD _)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hcauchy
  have ha : Tendsto (fun n => (Green.Energy.test h (t n)).value) atTop (𝓝 b.value) :=
    ((EnergySpace.valueL _).continuous.tendsto b).comp hb
  have hv' : Tendsto (fun n => eLpNorm (v n-z) 6 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) (fun _ => le_self_add)
  have hlim : Tendsto (fun n => (Green.Energy.test h (t n)).value) atTop (𝓝 (hu.toLp u)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hu).mpr
    have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Λ ^ (1/4:ℝ))) hv'
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_congr_ae ((Green.Energy.test_value h (t n)).sub (EventuallyEq.rfl (f := u)))]
    refine value_bound hc hΛ ?_ (fun _ hy => congrArg₂ (· - ·) (he' n hy) (he hy))
    refine Function.support_subset_iff'.mpr fun x hx => ?_
    rw [Pi.sub_apply,image_eq_zero_of_notMem_tsupport (mt (@ht' n x) hx),
      Function.support_subset_iff'.mp hs x hx,sub_self]
  refine ⟨b,?_⟩
  rw [tendsto_nhds_unique ha hlim]
  exact hu.coeFn_toLp

end Curvature.Weighted.Elliptic.Completion
