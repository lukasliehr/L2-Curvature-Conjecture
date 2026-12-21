import Curvature.Measure.Coarea.Temporal.Global
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Volume and integrated slice measure

Integrating the pushed-forward fibre measures defines the second Borel
measure of `st:coarea:temporal-density`. Its density relative to the
spacetime volume is the reciprocal of the positive continuous lapse.
The two measures have the same null sets, including arbitrary subsets.
-/

open Filter MeasureTheory Set Module Manifold TopologicalSpace
open scoped ENNReal Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea.TemporalSlab

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ V)
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {f : M → ℝ≥0∞}

def joint : Measure M := (volume.restrict J.carrier).bind (h.slice b)

omit [MeasurableSpace E] [BorelSpace E] in
theorem measurable_lintegral_slice (hf : Measurable f) :
    Measurable (fun r : ℝ => ∫⁻ p, f p ∂h.slice b r) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  exact (h.unweighted_coarea (stdOrthonormalBasis ℝ E) b hf).1

omit [MeasurableSpace E] [BorelSpace E] in
theorem measurable_slice : Measurable (h.slice b) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  convert
    h.measurable_lintegral_slice b (measurable_const.indicator hA :
      Measurable (A.indicator (1 : M → ℝ≥0∞))) using 1
  exact funext fun _ => (lintegral_indicator_one hA).symm

omit [MeasurableSpace E] [BorelSpace E] in
theorem joint_apply {A : Set M} (hA : MeasurableSet A) :
    h.joint b A = ∫⁻ r in J.carrier, h.slice b r A :=
  Measure.bind_apply hA (h.measurable_slice b).aemeasurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem lintegral_joint (hf : Measurable f) :
    (∫⁻ p, f p ∂h.joint b) = ∫⁻ r in J.carrier, ∫⁻ p, f p ∂h.slice b r :=
  Measure.lintegral_bind (h.measurable_slice b).aemeasurable hf.aemeasurable

theorem dV_eq_withDensity :
    h.dV a = (h.joint b).withDensity (fun p => ENNReal.ofReal (lapse I g t p)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hn := h.lapse_continuous.measurable.ennreal_ofReal
  rw [h.coarea a b hf,lintegral_withDensity_eq_lintegral_mul _ hn hf,
    h.lintegral_joint b (hn.mul hf)]
  simp only [Pi.mul_apply,mul_comm]

theorem joint_eq_withDensity :
    h.joint b = (h.dV a).withDensity (fun p => ENNReal.ofReal ((lapse I g t p)⁻¹)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hn : Measurable (fun p => ENNReal.ofReal ((lapse I g t p)⁻¹)) := h.lapse_continuous.measurable.inv.ennreal_ofReal
  rw [h.lintegral_joint b hf,← (h.unweighted_coarea a b hf).2,
    lintegral_withDensity_eq_lintegral_mul _ hn hf]
  simp only [Pi.mul_apply,mul_comm]

theorem null_iff (A : Set M) : h.dV a A = 0 ↔ h.joint b A = 0 := by
  constructor
  · rw [h.joint_eq_withDensity a b]
    exact fun hA => withDensity_absolutelyContinuous _ _ hA
  · rw [h.dV_eq_withDensity a b]
    exact fun hA => withDensity_absolutelyContinuous _ _ hA

omit [MeasurableSpace E] [BorelSpace E] in
theorem joint_properties : IsLocallyFiniteMeasure (h.joint b) ∧
    (∀ K, IsCompact K → h.joint b K < ⊤) ∧ SigmaFinite (h.joint b) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let c := stdOrthonormalBasis ℝ E
  obtain ⟨hl,_,hs⟩ := h.dV_properties c
  rw [h.joint_eq_withDensity c b]
  have hi := h.lapse_continuous.inv₀ (fun p => (h.lapse_pos p).ne')
  have hv := IsLocallyFiniteMeasure.withDensity_ofReal (μ := h.dV c) hi
  exact ⟨hv,fun _ hK => hK.measure_lt_top,inferInstance⟩

end Curvature.Coarea.TemporalSlab
