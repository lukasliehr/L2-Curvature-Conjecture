import Curvature.Measure.Coarea.NullMeasures.Disintegration
import Curvature.Measure.Coarea.NullMeasures.Compact
import Curvature.Measure.Coarea.NullMeasures.Complex
import Curvature.Analysis.Partition

/-!
# Continuity of the integrals over the levels

For `st:fd160-1:face-limit`. In a chart whose first two coordinates are the time and the label, the
integral over the level `u = s` is the integral of a function of the coordinates over the
hyperplane with label s. For a continuous function with compact support away from the caps this
function is continuous after extension by zero, so that its integral depends continuously on s. A
finite partition of unity gives the same for all supports.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {F : M → ℝ}

namespace SpacetimeChart

variable {D : E ≃L[ℝ] (ℝ × ℝ) × Plane} (X : SpacetimeChart I J t u D)

/-- The integrand of a level integral in an adapted chart, extended by zero. -/
def levelIntegrand (g : BilinearField I M) (F : M → ℝ) : E → ℝ :=
  X.source.indicator fun z => F (X.toFun z) * X.Jarea g z

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
theorem levelIntegrand_support (F : M → ℝ) :
    Function.support (X.levelIntegrand g F) ⊆ X.invFun '' tsupport F := by
  intro z hz
  have hs : z ∈ X.source := by
    by_contra h
    exact hz (indicator_of_notMem h _)
  have hF : F (X.toFun z) ≠ 0 := by
    intro h
    refine hz ((indicator_of_mem hs _).trans ?_)
    rw [h,zero_mul]
  exact ⟨X.toFun z,subset_tsupport F hF,X.left_inv' hs⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
theorem levelIntegrand_compact (hk : HasCompactSupport F) (hX : tsupport F ⊆ X.target) :
    IsCompact (X.invFun '' tsupport F) :=
  hk.isCompact.image_of_continuousOn (X.coordinates.continuousOn.mono hX)

omit [MeasurableSpace M] [BorelSpace M] in
theorem levelIntegrand_continuous (hg : SmoothMetric I g) (hF : Continuous F)
    (hk : HasCompactSupport F) (hX : tsupport F ⊆ X.target)
    (ht : ∀ p ∈ tsupport F, t p ∈ interior J.carrier) : Continuous (X.levelIntegrand g F) := by
  have hK := X.levelIntegrand_compact hk hX
  have ho : IsOpen (X.W ∩ timeRow D ⁻¹' interior J.carrier) :=
    X.open_W.inter (isOpen_interior.preimage (timeRow D).continuous)
  have hs : X.W ∩ timeRow D ⁻¹' interior J.carrier ⊆ X.source := by
    rw [X.source_eq]
    exact inter_subset_inter_right _ (preimage_mono interior_subset)
  have hsub : X.invFun '' tsupport F ⊆ X.W ∩ timeRow D ⁻¹' interior J.carrier := by
    rintro _ ⟨p,hp,rfl⟩
    have h₁ : X.invFun p ∈ X.source := X.map_target' (hX hp)
    rw [X.source_eq] at h₁
    refine ⟨h₁.1,?_⟩
    rw [mem_preimage,X.inv_time (hX hp)]
    exact ht p hp
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases h : z ∈ X.invFun '' tsupport F
  · have hc : ContinuousOn (fun z => F (X.toFun z) * X.Jarea g z) X.source :=
      (hF.comp_continuousOn X.parametrization.continuousOn).mul (X.continuous_area hg)
    refine ((hc.mono hs).continuousAt (ho.mem_nhds (hsub h))).congr ?_
    filter_upwards [ho.mem_nhds (hsub h)] with y hy
    exact (show X.levelIntegrand g F y = _ from indicator_of_mem (hs hy) _).symm
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h] with y hy
    by_contra hne
    exact hy (X.levelIntegrand_support F (Ne.symm hne))

omit [MeasurableSpace M] [BorelSpace M] in
theorem levelIntegrand_integral (hg : SmoothMetric I g) (hF : Continuous F)
    (hk : HasCompactSupport F) (hX : tsupport F ⊆ X.target)
    (ht : ∀ p ∈ tsupport F, t p ∈ interior J.carrier) :
    Continuous fun s => ∫ w : SheetModel, X.levelIntegrand g F (insertLabel D s w) := by
  have hc := X.levelIntegrand_continuous hg hF hk hX ht
  have hK : IsCompact (keepTime D '' (X.invFun '' tsupport F)) :=
    (X.levelIntegrand_compact hk hX).image (keepTime_smooth D).continuous
  have hi : Continuous fun p : ℝ × SheetModel => insertLabel D p.1 p.2 := by
    unfold insertLabel
    fun_prop
  refine (continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun s w => X.levelIntegrand g F (insertLabel D s w)) (hc.comp hi) hK).congr fun s => ?_
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
  by_contra hne
  exact hw ⟨_,X.levelIntegrand_support F hne,keepTime_insert D s w⟩

variable [SecondCountableTopology M]

/-- A level integral of a nonnegative function in the chart. -/
theorem level_integral_nonneg (hF : Continuous F) (h₀ : ∀ p, 0 ≤ F p) (hX : tsupport F ⊆ X.target)
    (s : ℝ) : ∫ q, F q.val ∂h.nuT s =
      ∫ w : SheetModel, X.levelIntegrand g F (insertLabel D s w) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hs : Function.support (fun p => ENNReal.ofReal (F p)) ⊆ X.target := by
    intro p hp
    refine hX (subset_tsupport F fun hz => hp ?_)
    change ENNReal.ofReal (F p) = 0
    rw [hz,ENNReal.ofReal_zero]
  have he (z : E) : X.areaIntegrand g (fun p => ENNReal.ofReal (F p)) z =
      ENNReal.ofReal (X.levelIntegrand g F z) := by
    unfold areaIntegrand levelIntegrand
    by_cases hz : z ∈ X.source
    · rw [indicator_of_mem hz,indicator_of_mem hz,ENNReal.ofReal_mul (h₀ _)]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,ENNReal.ofReal_zero]
  have hn (z : E) : 0 ≤ X.levelIntegrand g F z :=
    indicator_nonneg (fun z _ => mul_nonneg (h₀ _) (Real.sqrt_nonneg _)) z
  have hm : Measurable (X.levelIntegrand g F) := by
    have h₁ := (X.measurable_areaIntegrand h.metric.toSmoothMetric
      hF.measurable.ennreal_ofReal).ennreal_toReal
    refine (congrArg Measurable (funext fun z => ?_)).mp h₁
    exact (congrArg ENNReal.toReal (he z)).trans (ENNReal.toReal_ofReal (hn z))
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun q : Sheet u s => F q.val)
      (.of_forall fun q => h₀ q.val)
      (hF.measurable.comp measurable_subtype_coe).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := fun w => X.levelIntegrand g F (insertLabel D s w))
      (.of_forall fun w => hn _)
      (hm.comp (insertLabel_smooth D s).continuous.measurable).aestronglyMeasurable,
    h.nuT_integrand s X hF.measurable.ennreal_ofReal hs]
  exact congrArg ENNReal.toReal (lintegral_congr fun w => he _)

end SpacetimeChart

namespace NullSetting

variable [SecondCountableTopology M] {G : M → ℂ}

/-- Continuous functions with compact support are integrable on every level. -/
theorem level_integrable {X : Type*} [NormedAddCommGroup X] {G : M → X} (hG : Continuous G)
    (hk : HasCompactSupport G) (s : ℝ) :
    Integrable (fun q : Sheet u s => G q.val) (h.nuT s) ∧
      Integrable (fun q : Sheet u s => G q.val) (h.nuL s) := by
  haveI := h.nuT_locallyFinite s
  haveI := h.nuL_locallyFinite s
  have hc : IsClosed {q | u q = s} :=
    isClosed_eq (scalar_contMDiff h.smooth_u).continuous continuous_const
  have hs : HasCompactSupport fun q : Sheet u s => G q.val :=
    hk.comp_isClosedEmbedding hc.isClosedEmbedding_subtypeVal
  have hg : Continuous fun q : Sheet u s => G q.val := hG.comp continuous_subtype_val
  exact ⟨hg.integrable_of_hasCompactSupport hs,hg.integrable_of_hasCompactSupport hs⟩

theorem nuT_integral_chart {D : E ≃L[ℝ] (ℝ × ℝ) × Plane} (X : SpacetimeChart I J t u D)
    (hF : Continuous F) (hk : HasCompactSupport F) (hX : tsupport F ⊆ X.target)
    (ht : ∀ p ∈ tsupport F, t p ∈ interior J.carrier) :
    Continuous fun s => ∫ q : Sheet u s, F q.val ∂h.nuT s := by
  have key {R : ℝ → ℝ} (hR : Continuous R) (h₀ : R 0 = 0) (hn : ∀ x, 0 ≤ R x) :
      Continuous fun s => ∫ q : Sheet u s, R (F q.val) ∂h.nuT s := by
    have hs : tsupport (R ∘ F) ⊆ tsupport F := closure_mono fun p hp hz => hp (by
      change R (F p) = 0
      rw [hz,h₀])
    refine (X.levelIntegrand_integral h.metric.toSmoothMetric (hR.comp hF)
      (hk.comp_left h₀) (hs.trans hX) fun p hp => ht p (hs hp)).congr fun s => ?_
    exact (X.level_integral_nonneg h (hR.comp hF) (fun p => hn _) (hs.trans hX) s).symm
  have h₁ := key (R := fun x => (Real.toNNReal x : ℝ)) (by fun_prop) (by simp)
    fun x => by positivity
  have h₂ := key (R := fun x => (Real.toNNReal (-x) : ℝ)) (by fun_prop) (by simp)
    fun x => by positivity
  refine (h₁.sub h₂).congr fun s => ?_
  exact (integral_eq_integral_pos_part_sub_integral_neg_part
    (h.level_integrable hF hk s).1).symm

variable [T2Space M]

/-- The integral of a continuous function with compact support away from the caps over the level
`u = s` depends continuously on s. -/
theorem nuT_integral_continuous (hF : Continuous F) (hk : HasCompactSupport F)
    (ht : ∀ p ∈ tsupport F, t p ∈ interior J.carrier) :
    Continuous fun s => ∫ q : Sheet u s, F q.val ∂h.nuT s := by
  obtain ⟨N,idx,ρ,-,-,hρ,-,W,hW,hKW,hone⟩ := finite_smooth_partition I hk.isCompact
    (fun X : SpacetimeChart I J t u h.spacetimeSplit => X.target) (fun X => X.target_open)
    fun p _ => mem_iUnion.mpr (h.adapted _ p)
  have hs (i : Fin N) : tsupport (fun p => ρ i p * F p) ⊆ tsupport (ρ i) ∩ tsupport F :=
    subset_inter (tsupport_mul_subset_left) (tsupport_mul_subset_right)
  have hc (i : Fin N) : Continuous fun p => ρ i p * F p := (ρ i).contMDiff.continuous.mul hF
  have hk' (i : Fin N) : HasCompactSupport fun p => ρ i p * F p := hk.mul_left
  have he (p : M) : F p = ∑ i, ρ i p * F p := by
    by_cases hp : p ∈ tsupport F
    · rw [← Finset.sum_mul,hone p (hKW hp),one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp]
      simp
  have h₁ : Continuous fun s => ∑ i, ∫ q : Sheet u s, ρ i q.val * F q.val ∂h.nuT s :=
    continuous_finsetSum _ fun i _ => h.nuT_integral_chart (idx i) (hc i) (hk' i)
      ((hs i).trans (inter_subset_left.trans (hρ i).2)) fun p hp => ht p (hs i hp).2
  refine h₁.congr fun s => ?_
  rw [← integral_finsetSum _ fun i _ => (h.level_integrable (hc i) (hk' i) s).1]
  exact integral_congr_ae (.of_forall fun q => (he q.val).symm)

/-- The same for the measure `n dt dA_t` on the levels and complex functions. -/
theorem nuL_integral_continuous (hG : Continuous G) (hk : HasCompactSupport G)
    (ht : ∀ p ∈ tsupport G, t p ∈ interior J.carrier) :
    Continuous fun s => ∫ q : Sheet u s, G q.val ∂h.nuL s := by
  have hn : Continuous h.n := h.toTemporalSlab.lapse_continuous
  have key (L : ℂ →L[ℝ] ℝ) : Continuous fun s => ∫ q : Sheet u s, h.n q.val * L (G q.val)
      ∂h.nuT s := by
    have hs : tsupport (fun p => h.n p * L (G p)) ⊆ tsupport G :=
      closure_mono fun p hp hz => hp (by
        change h.n p * L (G p) = 0
        rw [hz,map_zero,mul_zero])
    refine h.nuT_integral_continuous (hn.mul (L.continuous.comp hG)) ?_ fun p hp => ht p (hs hp)
    exact hk.isCompact.of_isClosed_subset (isClosed_tsupport _) hs
  have hd (s : ℝ) (f : Sheet u s → ℝ) : ∫ q, f q ∂h.nuL s = ∫ q, h.n q.val * f q ∂h.nuT s := by
    have hm : Measurable fun q : Sheet u s => ENNReal.ofReal (h.n q.val) :=
      (hn.measurable.comp measurable_subtype_coe).ennreal_ofReal
    rw [nuL,integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun q => by
      simp only [ENNReal.toReal_ofReal (h.n_pos q.val).le,smul_eq_mul])
  have h₁ := Complex.continuous_ofReal.comp (key Complex.reCLM)
  have h₂ := Complex.continuous_ofReal.comp (key Complex.imCLM)
  refine (h₁.add (h₂.mul (continuous_const (y := Complex.I)))).congr fun s => ?_
  have hi := (h.level_integrable hG hk s).2
  rw [← integral_re_add_im hi]
  simp only [← hd]
  rfl

end NullSetting
end Curvature.Coarea
