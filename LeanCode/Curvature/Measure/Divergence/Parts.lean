import Curvature.Measure.Divergence.Chart
import Curvature.Measure.CompactIntegrals

/-!
# Compactly supported integration by parts in a chart

Part 2, Lemma 10.54 (`st:geometry:divergence-lemma`). Only the intersection
of the supports is required to be compact. Each signed coordinate integral
equals its intrinsic counterpart, hence is independent of the chart.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Topology Manifold

noncomputable section

namespace Curvature

open Chart Atlas

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

include b in
/-- The Euclidean trace integral is zero by applying the compact partial
lemma in each orthonormal direction, including the empty sum. -/
theorem integral_trace_compact {U K : Set E} (ho : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) {Z : E → E} (hZ : ContDiffOn ℝ 1 Z U) (hz : ∀ x ∈ U \ K, Z x = 0) :
    (∫ y in U, traceL (fderiv ℝ Z y)) = 0 := by
  let L : ι → E →L[ℝ] ℝ := fun i ↦ innerSL ℝ (b i)
  let A := fun i y ↦ fderiv ℝ (L i ∘ Z) y (b i)
  have he : EqOn (fun y ↦ traceL (fderiv ℝ Z y)) (fun y ↦ ∑ i, A i y) U := by
    intro y hy
    dsimp only
    rw [traceL_eq_sum _ b.toBasis]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd := (hZ.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero
    unfold A
    rw [fderiv_comp y (L i).differentiableAt hd, ContinuousLinearMap.fderiv,
      b.coe_toBasis_repr_apply, b.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    rfl
  have hi (i) : IntegrableOn (A i) U ∧ (∫ y in U, A i y) = 0 :=
    compact_partial_open ho hk hs ((L i).contDiff.comp_contDiffOn hZ)
      (fun x hx ↦ by simp [hz x hx]) (b.orthonormal.1 i)
  rw [setIntegral_congr_fun ho.measurableSet he,
    integral_finsetSum _ (fun i _ ↦ (hi i).1)]
  exact Finset.sum_eq_zero fun i _ ↦ (hi i).2

variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {g : BilinearField 𝓘(ℝ, E) M}
    {V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p} {φ : M → ℝ} {p : M}
local notation "I" => 𝓘(ℝ, E)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem vector_action_support :
    Function.support (fun p ↦ mvfderiv I φ p (V p)) ⊆ tsupport φ ∩ vectorSupport V := by
  intro p hp
  constructor
  · by_contra hφ
    have he := notMem_tsupport_iff_eventuallyEq.mp hφ
    have hz : mvfderiv I φ p = 0 := by
      exact (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, ℝ))).trans (mvfderiv_const («I» := I) (0 : ℝ))
    exact hp (by simp [hz])
  · by_contra hV
    exact hp (by simp [(vector_zero_near hV).self_of_nhds])

namespace SmoothMetric

omit [MeasurableSpace E] [BorelSpace E] in
theorem divergence_product_support (hg : SmoothMetric I g)
    (hV : ContMDiff I (I).tangent 1 (T% V)) :
    Function.support (fun p ↦ φ p * hg.divergence V p) ⊆ tsupport φ ∩ vectorSupport V := by
  intro p hp
  have hm := mul_ne_zero_iff.mp hp
  exact ⟨subset_closure hm.1, by_contra fun h ↦ hm.2 (hg.divergence_eq_zero hV h)⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

theorem integrable_parts (hg : SmoothMetric I g) (hV : ContMDiff I (I).tangent 1 (T% V))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ) (hK : IsCompact (tsupport φ ∩ vectorSupport V)) :
    Integrable (fun p ↦ φ p * hg.divergence V p) (hg.volumeMeasure b) ∧
    Integrable (fun p ↦ mvfderiv I φ p (V p)) (hg.volumeMeasure b) := by
  haveI := (hg.volumeMeasure_properties b).1
  exact ⟨(hφ.continuous.mul (hg.divergence_continuous hV)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK (hg.divergence_product_support hV)),
    (vector_action_continuous hV hφ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK vector_action_support)⟩

theorem parts_chart_integrals (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hV : ContMDiff I (I).tangent 1 (T% V)) (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    (hK : IsCompact (tsupport φ ∩ vectorSupport V))
    (hs : tsupport φ ∩ vectorSupport V ⊆ χ.source) :
    let J := metricDensity b ∘ coefficients χ g
    let A := fun p ↦ φ p * hg.divergence V p
    let B := fun p ↦ mvfderiv I φ p (V p)
    IntegrableOn (fun y ↦ A (χ.symm y) * J y) χ.target ∧
    IntegrableOn (fun y ↦ B (χ.symm y) * J y) χ.target ∧
    (∫ y in χ.target, A (χ.symm y) * J y) = (∫ p, A p ∂hg.volumeMeasure b) ∧
    (∫ y in χ.target, B (χ.symm y) * J y) = ∫ p, B p ∂hg.volumeMeasure b := by
  obtain ⟨hA, hB⟩ := hg.integrable_parts b hV hφ hK
  obtain ⟨ha, he⟩ := hg.integral_chart b hχ hA ((hg.divergence_product_support hV).trans hs)
  obtain ⟨hb, hf⟩ := hg.integral_chart b hχ hB (vector_action_support.trans hs)
  exact ⟨ha, hb, he, hf⟩

theorem coordinate_parts (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hV : ContMDiff I (I).tangent 1 (T% V)) (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    (hK : IsCompact (tsupport φ ∩ vectorSupport V))
    (hs : tsupport φ ∩ vectorSupport V ⊆ χ.source) :
    let J := metricDensity b ∘ coefficients χ g
    (∫ y in χ.target, φ (χ.symm y) * hg.divergence V (χ.symm y) * J y) =
      -(∫ y in χ.target, mvfderiv I φ (χ.symm y) (V (χ.symm y)) * J y) := by
  let J := metricDensity b ∘ coefficients χ g
  let Y := vectorCoords χ V
  let Z := fun y ↦ J y • Y y
  let W := fun y ↦ (φ ∘ χ.symm) y • Z y
  have hG := hg.chart_metric hχ
  have hJ : ContDiffOn ℝ 1 J χ.target := (hG.density_smooth b).of_le (by simp)
  have hY : ContDiffOn ℝ 1 Y χ.target := vectorCoords_C1 hχ hV
  have hZ : ContDiffOn ℝ 1 Z χ.target := hJ.smul hY
  have hW : ContDiffOn ℝ 1 W χ.target := (scalar_C1 hχ hφ).smul hZ
  let K := tsupport φ ∩ vectorSupport V
  have hk : IsCompact (χ '' K) := hK.image_of_continuousOn (χ.continuousOn.mono hs)
  have hsub : χ '' K ⊆ χ.target := (image_mono hs).trans χ.mapsTo.image_subset
  have hw (y) (hy : y ∈ χ.target \ (χ '' K)) : W y = 0 := by
    obtain ⟨p, hp, rfl⟩ := χ.surjOn hy.1
    have hn : p ∉ K := fun h ↦ hy.2 ⟨p, h, rfl⟩
    by_cases h : p ∈ tsupport φ
    · have hzero := (vector_zero_near (V := V) (p := p) (fun hv ↦ hn ⟨h, hv⟩)).self_of_nhds
      simp [W, Z, Y, vectorCoords_apply hχ hp, hzero]
    · simp [W, χ.left_inv hp, image_eq_zero_of_notMem_tsupport h]
  let A := fun y ↦ φ (χ.symm y) * hg.divergence V (χ.symm y) * J y
  let B := fun y ↦ mvfderiv I φ (χ.symm y) (V (χ.symm y)) * J y
  have he : EqOn (fun y ↦ traceL (fderiv ℝ W y)) (fun y ↦ A y + B y) χ.target := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := χ.surjOn hy
    have hf := ((scalar_C1 hχ hφ).contDiffAt (χ.open_target.mem_nhds hy)).differentiableAt
      one_ne_zero
    have hz := (hZ.contDiffAt (χ.open_target.mem_nhds hy)).differentiableAt one_ne_zero
    have hv := (hV p).mdifferentiableAt one_ne_zero
    change traceL (fderiv ℝ (fun y ↦ (φ ∘ χ.symm) y • Z y) (χ p)) = A (χ p) + B (χ p)
    rw [trace_smul_deriv hf hz]
    have htrace : traceL (fderiv ℝ Z (χ p)) = hg.divergence V p * J (χ p) := by
      rw [hg.divergence_inChart hχ hp hv]
      exact (hG.divergence_density hy b (differentiableAt_vectorCoords hχ hp hv)).symm
    rw [htrace]
    unfold Z Y A B
    rw [map_smul, smul_eq_mul, vectorCoords_action hχ hp ((hφ p).mdifferentiableAt one_ne_zero),
      Function.comp_apply, χ.left_inv hp]
    ring
  obtain ⟨ha, hb, _, _⟩ := hg.parts_chart_integrals b hχ hV hφ hK hs
  have hzero := integral_trace_compact b χ.open_target hk hsub hW hw
  rw [setIntegral_congr_fun χ.open_target.measurableSet he, integral_add ha hb] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

theorem parts_on_chart (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hV : ContMDiff I (I).tangent 1 (T% V)) (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    (hK : IsCompact (tsupport φ ∩ vectorSupport V))
    (hs : tsupport φ ∩ vectorSupport V ⊆ χ.source) :
    (∫ p, φ p * hg.divergence V p ∂hg.volumeMeasure b) =
      -(∫ p, mvfderiv I φ p (V p) ∂hg.volumeMeasure b) := by
  obtain ⟨_, _, ha, hb⟩ := hg.parts_chart_integrals b hχ hV hφ hK hs
  exact ha.symm.trans ((hg.coordinate_parts b hχ hV hφ hK hs).trans (congrArg Neg.neg hb))

end SmoothMetric
end Curvature
