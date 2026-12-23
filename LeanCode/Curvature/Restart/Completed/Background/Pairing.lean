import Curvature.Measure.ChartDensity.Embedding
import Curvature.Measure.Coarea.Parts

/-!
# Weak derivatives along a face

Item 4 of `st:restart:completed-wave:background`. The face is any boundaryless manifold with a
smooth metric and a positive density `j`. For an embedded face take the induced Euclidean metric,
`smooth_embedded_metric_of_positive`. The adjoint of a tangent field acting on tests has a
coordinate form which depends only on the density of the measure in the chart.
-/

open Filter MeasureTheory Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Restart.Completed.Background

open Atlas Chart Coarea

set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

local notation "I" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "R" => 𝓘(ℝ,ℝ)

theorem action_ofReal {ψ : M → ℝ} {p : M} (hψ : MDifferentiableAt I R ψ p) (v : TangentSpace I p) :
    mvfderiv I (fun p => (ψ p : ℂ)) p v = (mvfderiv I ψ p v : ℂ) := by
  have he := mfderiv_comp_apply p
    (Complex.ofRealCLM.differentiableAt.mdifferentiableAt (x := ψ p)) hψ v
  rw [mfderiv_eq_fderiv,Complex.ofRealCLM.fderiv] at he
  exact he

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (hg : SmoothMetric 𝓘(ℝ,E) g) (X : ∀ p : M, TangentSpace 𝓘(ℝ,E) p) (j ψ : M → ℝ)

/-- The divergence of `ψX` for the measure with density `j`. -/
def testDivergence (p : M) : ℝ :=
  mvfderiv I ψ p (X p) + ψ p * (hg.divergence X p + mvfderiv I (Real.log ∘ j) p (X p))

section Chart

variable {X j ψ} {χ : OpenPartialHomeomorph M E} {p : M}

theorem trace_components {Z : E → E} {x : E}
    (hZ : DifferentiableAt ℝ Z x) :
    traceL (fderiv ℝ Z x) = ∑ i, fderiv ℝ (fun y => b.repr (Z y) i) x (b i) := by
  rw [traceL_eq_sum _ b.toBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := ((innerSL ℝ (b i)).hasFDerivAt.comp x hZ.hasFDerivAt).fderiv
  have he : (fun y => b.repr (Z y) i) = innerSL ℝ (b i) ∘ Z :=
    funext fun y => b.repr_apply_apply _ _
  rw [he,h,b.coe_toBasis_repr_apply,b.repr_apply_apply,OrthonormalBasis.coe_toBasis]
  rfl

/-- In a chart where the measure has density `B`, the coefficient is `B⁻¹ ∂ᵢ(B ψ Xⁱ)`. -/
theorem testDivergence_chart (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hX : MDifferentiableAt I (I).tangent (T% X) p) (hj : MDifferentiableAt I R j p)
    (hψ : MDifferentiableAt I R ψ p) (h₀ : 0 < j p) :
    let B := fun y => j (χ.symm y) * metricDensity b (coefficients χ g y)
    testDivergence hg X j ψ p = (B (χ p))⁻¹ *
      ∑ i, fderiv ℝ (fun y => B y * ψ (χ.symm y) * b.repr (vectorCoords χ X y) i) (χ p) (b i) := by
  intro B
  let J := fun y => metricDensity b (coefficients χ g y)
  let Y := vectorCoords χ X
  have hG := hg.chart_metric hχ
  have ht := χ.open_target.mem_nhds (χ.map_source hp)
  have hJ : DifferentiableAt ℝ J (χ p) :=
    ((hG.density_smooth b).contDiffAt ht).differentiableAt (by simp)
  have hY : DifferentiableAt ℝ Y (χ p) := differentiableAt_vectorCoords hχ hp hX
  have hc {u : M → ℝ} (hu : MDifferentiableAt I R u p) :
      DifferentiableAt ℝ (u ∘ χ.symm) (χ p) := by
    have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
      (by simp)
    have hu' : MDifferentiableAt I R u (χ.symm (χ p)) := by rwa [χ.left_inv hp]
    exact mdifferentiableAt_iff_differentiableAt.mp (hu'.comp (χ p) hi)
  have hj' := hc hj
  have hψ' := hc hψ
  have hZ : DifferentiableAt ℝ (fun y => J y • Y y) (χ p) := hJ.smul hY
  have hw : DifferentiableAt ℝ (fun y => (j ∘ χ.symm) y * (ψ ∘ χ.symm) y) (χ p) := hj'.mul hψ'
  have he : (fun y => (B y * ψ (χ.symm y)) • Y y) =
      fun y => ((j ∘ χ.symm) y * (ψ ∘ χ.symm) y) • (J y • Y y) := by
    funext y
    rw [smul_smul]
    congr 1
    simp only [B,J,Function.comp_apply]
    ring
  have hs : (∑ i, fderiv ℝ (fun y => B y * ψ (χ.symm y) * b.repr (vectorCoords χ X y) i) (χ p)
      (b i)) = traceL (fderiv ℝ (fun y => (B y * ψ (χ.symm y)) • Y y) (χ p)) := by
    rw [trace_components b (by rw [he]; exact hw.smul hZ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext y
    rw [map_smul]
    rfl
  have hd := hg.divergence_formula hχ hp hX b
  have hJ₀ : J (χ p) ≠ 0 := (metricDensity_pos b (hG.invertible _ (χ.map_source hp))).ne'
  rw [eq_inv_mul_iff_mul_eq₀ hJ₀] at hd
  have hl := Parts.log_action hj h₀ (X p)
  rw [hs,he,trace_smul_deriv hw hZ,← hd,fderiv_fun_mul hj' hψ',map_smul]
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply,χ.left_inv hp]
  rw [vectorCoords_action hχ hp hψ,vectorCoords_action hχ hp hj,testDivergence,hl]
  simp only [B,χ.left_inv hp]
  change _ = (j p * J (χ p))⁻¹ * _
  field_simp
  ring

end Chart

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M]

/-- The measure on the face. -/
def faceMeasure : Measure M := (hg.volumeMeasure b).withDensity fun p => ENNReal.ofReal (j p)

/-- The weak pairing `⟨Xf,ψ⟩`. -/
def facePairing (f : M → ℂ) : ℂ :=
  -∫ p, f p * (testDivergence hg X j ψ p : ℂ) ∂faceMeasure b hg j

variable {X j ψ} (hX : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent 1 (T% X))
    (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 j) (h₀ : ∀ p, 0 < j p)
    (hψ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 ψ) (hk : HasCompactSupport ψ)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
include hX hj h₀ hψ in
theorem testDivergence_continuous : Continuous (testDivergence hg X j ψ) :=
  (vector_action_continuous hX hψ).add (hψ.continuous.mul
    ((hg.divergence_continuous hX).add (Parts.continuous_log hX hj h₀)))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
theorem testDivergence_zero {p : M} (hp : p ∉ tsupport ψ) : testDivergence hg X j ψ p = 0 := by
  have h : mvfderiv I ψ p (X p) = 0 := by
    by_contra h
    exact hp (vector_action_support (φ := ψ) (V := X) h).1
  rw [testDivergence,h,image_eq_zero_of_notMem_tsupport hp,zero_mul,add_zero]

omit [T2Space M] in
include hj in
theorem faceMeasure_local : IsLocallyFiniteMeasure (faceMeasure b hg j) :=
  haveI := (hg.volumeMeasure_properties b).1
  IsLocallyFiniteMeasure.withDensity_ofReal hj.continuous

omit [T2Space M] in
include hj h₀ in
/-- In a chart the measure has density `j √|det g|`. -/
theorem faceMeasure_chart {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {F : M → ℝ} (hF : Integrable F (faceMeasure b hg j)) (hs : Function.support F ⊆ χ.source) :
    ∫ p, F p ∂faceMeasure b hg j =
      ∫ y in χ.target, F (χ.symm y) * (j (χ.symm y) * metricDensity b (coefficients χ g y)) := by
  have hm := hj.continuous.measurable.ennreal_ofReal
  have ht : ∀ᵐ p ∂hg.volumeMeasure b, ENNReal.ofReal (j p) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul' hm ht).mp hF
  rw [faceMeasure,integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [ENNReal.toReal_ofReal (h₀ _).le,smul_eq_mul] at hi ⊢
  refine ((hg.integral_chart b hχ hi ?_).2.symm).trans (integral_congr_ae (.of_forall fun y => ?_))
  · exact fun p hp => hs fun h => hp (by simp [h])
  · dsimp only
    ring

include hX hj h₀ hψ hk in
/-- The pairing converges for a locally square integrable function. -/
theorem facePairing_integrable {f : M → ℂ}
    (hf : ∀ K, IsCompact K → MemLp f 2 ((faceMeasure b hg j).restrict K)) :
    Integrable (fun p => f p * (testDivergence hg X j ψ p : ℂ)) (faceMeasure b hg j) := by
  haveI := faceMeasure_local b hg hj
  have hc := testDivergence_continuous hg hX hj h₀ hψ
  have hK : IsCompact (tsupport ψ) := hk
  haveI : IsFiniteMeasure ((faceMeasure b hg j).restrict (tsupport ψ)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hi : IntegrableOn (fun p => f p * (testDivergence hg X j ψ p : ℂ)) (tsupport ψ)
      (faceMeasure b hg j) := by
    refine ((hf _ hK).integrable (by norm_num)).mul_bdd (c := D)
      (Complex.continuous_ofReal.comp hc).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    rw [Complex.norm_real]
    exact hD p hp
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  intro p hp
  by_contra h
  exact hp (by simp [testDivergence_zero hg h])

include hX hj h₀ hψ hk in
/-- For a C¹ function the weak pairing is the classical one. -/
theorem facePairing_classical {f : M → ℂ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) 1 f) :
    facePairing b hg X j ψ f =
      ∫ p, mvfderiv 𝓘(ℝ,E) f p (X p) * (ψ p : ℂ) ∂faceMeasure b hg j := by
  have hψ' : ContMDiff I C 1 fun p => (ψ p : ℂ) := Complex.ofRealCLM.contDiff.contMDiff.comp hψ
  have hs : tsupport (fun p => (ψ p : ℂ)) ⊆ tsupport ψ :=
    closure_mono fun p hp h => hp (by simp [h])
  have hc : IsCompact (tsupport (fun p => (ψ p : ℂ)) ∩ tsupport f) :=
    (IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hs).inter_right (isClosed_tsupport _)
  have h := Parts.weighted b hg hX hj h₀ hψ' hf hc
  refine Eq.trans ?_ (h.symm.trans (integral_congr_ae (.of_forall fun p => mul_comm _ _)))
  rw [facePairing]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun p => ?_))
  dsimp only
  rw [action_ofReal (hψ.mdifferentiable one_ne_zero p),testDivergence]
  simp only [Complex.real_smul]
  push_cast
  ring

end Curvature.Restart.Completed.Background
