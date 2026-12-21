import Curvature.Measure.Coarea.NullMeasures.Joint
import Curvature.Measure.Coarea.NullMeasures.Chart

/-!
# Disintegration over a continuously varying label

For sc:coarea:null-measures (iii), each section integral is measurable
in the real label. The radiation and time weights are kept distinct.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting


structure SheetDisintegration {M : Type*} [MeasurableSpace M] {u : M → ℝ}
    (μ : Measure M) (ν : ∀ s, Measure (Sheet u s)) (w : M → ℝ) : Prop where
  measurable : Measurable w
  nonneg : ∀ p, 0 ≤ w p
  sections : ∀ f : M → ℝ≥0∞, Measurable f →
    Measurable (fun s => ∫⁻ q, f q.val * ENNReal.ofReal (w q.val) ∂ν s)
  disintegrate : ∀ f : M → ℝ≥0∞, Measurable f →
    (∫⁻ p, f p ∂μ) = ∫⁻ s : ℝ, ∫⁻ q, f q.val * ENNReal.ofReal (w q.val) ∂ν s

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


omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V] in
theorem nuT_measurable (hf : Measurable f) :
    Measurable (fun s => ∫⁻ q, f q.val ∂h.nuT s) := by
  simp_rw [h.nuT_ambient _ hf]
  exact (h.measurable_lintegral_section hf).lintegral_prod_left'

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V] in
theorem nuL_measurable (hf : Measurable f) :
    Measurable (fun s => ∫⁻ q, f q.val ∂h.nuL s) := by
  simp_rw [h.nuL_ambient _ hf]
  exact (h.measurable_lintegral_section
    (hf.mul h.toTemporalSlab.lapse_continuous.measurable.ennreal_ofReal)).lintegral_prod_left'

omit [MeasurableSpace E] [BorelSpace E] in
theorem joint_disintegration : SheetDisintegration (h.toTemporalSlab.joint b) h.nuT h.b := by
  have hb : Measurable h.b := (scalar_contMDiff h.smooth_b).continuous.measurable
  refine ⟨hb, fun p => (h.b_pos p).le,fun f hf => h.nuT_measurable (hf.mul hb.ennreal_ofReal),?_⟩
  intro f hf
  have H : Measurable (fun p => f p * ENNReal.ofReal (h.b p)) := hf.mul hb.ennreal_ofReal
  rw [h.joint_density b hf, h.jointArea_label H]
  exact lintegral_congr fun s => (h.nuT_ambient s H).symm

theorem volume_disintegration : SheetDisintegration (h.toTemporalSlab.dV a) h.nuL h.b := by
  have hb : Measurable h.b := (scalar_contMDiff h.smooth_b).continuous.measurable
  have hn : Measurable h.n := h.toTemporalSlab.lapse_continuous.measurable
  refine ⟨hb, fun p => (h.b_pos p).le,fun f hf => h.nuL_measurable (hf.mul hb.ennreal_ofReal),?_⟩
  intro f hf
  have H : Measurable (fun p => f p * ENNReal.ofReal (h.b p)) := hf.mul hb.ennreal_ofReal
  have K : Measurable (fun p => f p * ENNReal.ofReal (h.n p) * ENNReal.ofReal (h.b p)) :=
    (hf.mul hn.ennreal_ofReal).mul hb.ennreal_ofReal
  rw [h.spacetime_density a hf, h.jointArea_label K]
  refine lintegral_congr fun s => Eq.trans ?_ (h.nuL_ambient s H).symm
  exact lintegral_congr fun r => lintegral_congr fun p => mul_right_comm _ _ _

theorem volume_disintegration_time :
    SheetDisintegration (h.toTemporalSlab.dV a) h.nuT (fun p => h.n p * h.b p) := by
  have hb : Measurable h.b := (scalar_contMDiff h.smooth_b).continuous.measurable
  have hn : Measurable h.n := h.toTemporalSlab.lapse_continuous.measurable
  have hw : Measurable (fun p => h.n p * h.b p) := hn.mul hb
  refine ⟨hw,fun p => mul_nonneg (h.n_pos p).le (h.b_pos p).le,
    fun f hf => h.nuT_measurable (hf.mul hw.ennreal_ofReal),?_⟩
  intro f hf
  have H : Measurable (fun p => f p * ENNReal.ofReal (h.n p * h.b p)) := hf.mul hw.ennreal_ofReal
  have K : Measurable (fun p => f p * ENNReal.ofReal (h.n p) * ENNReal.ofReal (h.b p)) :=
    (hf.mul hn.ennreal_ofReal).mul hb.ennreal_ofReal
  rw [h.spacetime_density a hf, h.jointArea_label K]
  refine lintegral_congr fun s => Eq.trans ?_ (h.nuT_ambient s H).symm
  exact lintegral_congr fun r => lintegral_congr fun p => by
    rw [ENNReal.ofReal_mul (h.n_pos p).le,mul_assoc]

end NullSetting
end Curvature.Coarea
