import Curvature.Measure.Coarea.NullMeasures.Slice
import Curvature.Measure.Coarea.NullMeasures.Measures

/-!
# Joint area disintegration on the temporal slab

Part (i) of sc:coarea:null-measures. First use the same countably many
charts on each time level. Then integrate against the real time measure.
No integrability or finiteness hypothesis is made for nonnegative data.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting


namespace NullSetting
variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {f : M → ℝ≥0∞}
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ V)


omit [MeasurableSpace E] [BorelSpace E] in
theorem slice_decomposition (hf : Measurable f) (r : ℝ) :
    (∫⁻ p, f p ∂h.toTemporalSlab.slice b r) =
      ∫⁻ s : ℝ, ∫⁻ p, f p * ENNReal.ofReal (h.b p) ∂h.sectionMeasure r s := by
  cases isEmpty_or_nonempty M with
  | inl he =>
    have H : ∀ μ : Measure M, μ = 0 := fun μ => Subsingleton.elim _ _
    simp only [H,lintegral_zero_measure,lintegral_zero]
  | inr hn =>
    obtain ⟨B,hB,hd,hc,hX⟩ := h.chart_partition
    let W (p) := ENNReal.ofReal (h.b p)
    have hW : Measurable W := (scalar_contMDiff h.smooth_b).continuous.measurable.ennreal_ofReal
    let F n := (B n).indicator f
    let G n s := ∫⁻ p, F n p * W p ∂h.sectionMeasure r s
    have hg (n : ℕ) : Measurable (G n) := by
      have hm := h.measurable_lintegral_section ((hf.indicator (hB n)).mul hW)
      exact hm.comp (measurable_const.prodMk measurable_id)
    have hi (n : ℕ) :
        (∫⁻ p in B n, f p ∂h.toTemporalSlab.slice b r) = ∫⁻ s : ℝ, G n s := by
      obtain ⟨X,hx⟩ := hX n
      rw [← lintegral_indicator (hB n)]
      exact X.lintegral_slice h b (hf.indicator (hB n)) (support_indicator_subset.trans hx) r
    have he (s : ℝ) : (∫⁻ p, f p * ENNReal.ofReal (h.b p) ∂h.sectionMeasure r s) =
        ∑' n, G n s := by
      conv_lhs => rw [← setLIntegral_univ, ← hc, lintegral_iUnion hB hd]
      refine tsum_congr fun n => ?_
      rw [← lintegral_indicator (hB n)]
      exact lintegral_congr fun p => indicator_mul_left _ _ W
    simp_rw [he]
    rw [lintegral_tsum (fun n => (hg n).aemeasurable)]
    conv_lhs => rw [← setLIntegral_univ,← hc,lintegral_iUnion hB hd]
    exact tsum_congr hi

/-- The measure dt du dμ on spacetime. The time variable is restricted
to precisely the given interval, including either possible endpoint. -/
def jointArea : Measure M :=
  ((volume.restrict J.carrier).prod volume).bind
    (fun z : ℝ × ℝ => h.sectionMeasure z.1 z.2)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V] in
theorem lintegral_jointArea (hf : Measurable f) :
    (∫⁻ p, f p ∂h.jointArea) =
      ∫⁻ z : ℝ × ℝ, (∫⁻ p, f p ∂h.sectionMeasure z.1 z.2)
        ∂(volume.restrict J.carrier).prod volume :=
  Measure.lintegral_bind h.measurable_sectionMeasure.aemeasurable hf.aemeasurable

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V] in
theorem jointArea_time (hf : Measurable f) :
    (∫⁻ p, f p ∂h.jointArea) =
      ∫⁻ r in J.carrier, ∫⁻ s : ℝ, ∫⁻ p, f p ∂h.sectionMeasure r s :=
  (h.lintegral_jointArea hf).trans (lintegral_prod _ (h.measurable_lintegral_section hf).aemeasurable)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V] in
theorem jointArea_label (hf : Measurable f) :
    (∫⁻ p, f p ∂h.jointArea) =
      ∫⁻ s : ℝ, ∫⁻ r in J.carrier, ∫⁻ p, f p ∂h.sectionMeasure r s :=
  (h.lintegral_jointArea hf).trans (lintegral_prod_symm _ (h.measurable_lintegral_section hf).aemeasurable)

omit [MeasurableSpace E] [BorelSpace E] in
theorem joint_density (hf : Measurable f) :
    (∫⁻ p, f p ∂h.toTemporalSlab.joint b) =
      ∫⁻ p, f p * ENNReal.ofReal (h.b p) ∂h.jointArea := by
  have hw : Measurable (fun p => f p * ENNReal.ofReal (h.b p)) :=
    hf.mul (scalar_contMDiff h.smooth_b).continuous.measurable.ennreal_ofReal
  rw [h.toTemporalSlab.lintegral_joint b hf,h.jointArea_time hw]
  exact lintegral_congr fun r => h.slice_decomposition b hf r

theorem spacetime_density (hf : Measurable f) :
    (∫⁻ p, f p ∂h.toTemporalSlab.dV a) =
      ∫⁻ p, f p * ENNReal.ofReal (h.n p) * ENNReal.ofReal (h.b p) ∂h.jointArea := by
  let c := stdOrthonormalBasis ℝ V
  have hn : Measurable (fun p => f p * ENNReal.ofReal (h.n p)) :=
    hf.mul h.toTemporalSlab.lapse_continuous.measurable.ennreal_ofReal
  exact (h.toTemporalSlab.coarea a c hf).trans
    ((h.toTemporalSlab.lintegral_joint c hn).symm.trans (h.joint_density c hn))

omit [MeasurableSpace E] [BorelSpace E] in
theorem joint_withDensity :
    h.toTemporalSlab.joint b = h.jointArea.withDensity (fun p => ENNReal.ofReal (h.b p)) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hb := (scalar_contMDiff h.smooth_b).continuous.measurable.ennreal_ofReal
  rw [h.joint_density b hF,lintegral_withDensity_eq_lintegral_mul _ hb hF]
  exact lintegral_congr fun _ => mul_comm _ _

theorem dV_withDensity :
    h.toTemporalSlab.dV a = h.jointArea.withDensity (fun p => ENNReal.ofReal (h.n p * h.b p)) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hm : Measurable (fun p => ENNReal.ofReal (h.n p * h.b p)) :=
    (h.toTemporalSlab.lapse_continuous.measurable.mul
      (scalar_contMDiff h.smooth_b).continuous.measurable).ennreal_ofReal
  rw [h.spacetime_density a hF,lintegral_withDensity_eq_lintegral_mul _ hm hF]
  exact lintegral_congr fun p => by rw [Pi.mul_apply,ENNReal.ofReal_mul (h.n_pos p).le,mul_assoc,mul_comm]

end NullSetting
end Curvature.Coarea
