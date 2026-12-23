import Curvature.Measure.Coarea.Regular

/-!
# The area of a level in an adapted chart

For the last formula of `st:fm158-1:region-data`. Let `χ` be a chart of a Riemannian manifold and
`L` a linear splitting of its model space, so that the first component of `L ∘ χ` is the function u.
Then `y ↦ χ⁻¹(L⁻¹(s,y))` parametrizes the part of the level `{u = s}` in the chart, and the induced
area is `√det(g_AB) dy` with the metric `g_AB` on the directions of y.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Coarea.RegularLevel

open Chart

variable {E M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : BilinearField 𝓘(ℝ,E) M} {U : Set M} {u : M → ℝ} {χ : OpenPartialHomeomorph M E}

local notation "I" => 𝓘(ℝ,E)

/-- The metric in the directions of `y`, in the coordinates `(z,y) = L(χ(x))`. -/
def sideMatrix {κ : Type*} (g : BilinearField 𝓘(ℝ,E) M) (χ : OpenPartialHomeomorph M E)
    (L : E ≃L[ℝ] ℝ × F) (b : κ → F) (z : ℝ × F) : Matrix κ κ ℝ :=
  Matrix.of fun i k => Atlas.coefficients χ g (L.symm z) (L.symm (0,b i)) (L.symm (0,b k))

variable (h : RegularLevel g U u) (e : F ≃ₗᵢ[ℝ] Free E) (L : E ≃L[ℝ] ℝ × F)

/-- The change from the splitting L to the splitting of the level library. -/
def splitChange : E ≃L[ℝ] E :=
  (L.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e.toContinuousLinearEquiv)).trans
    h.split.symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem split_splitChange (v : E) : h.split (h.splitChange e L v) = ((L v).1,e (L v).2) :=
  h.split.apply_symm_apply _

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem splitChange_symm (s : ℝ) (y : F) :
    (h.splitChange e L).symm (h.split.symm (s,e y)) = L.symm (s,y) := by
  rw [ContinuousLinearEquiv.symm_apply_eq,ContinuousLinearEquiv.symm_apply_eq,split_splitChange,
    L.apply_symm_apply]

variable (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hU : χ.source ⊆ U)
    (hL : ∀ x ∈ χ.source, (L (χ x)).1 = u x)

/-- The chart of the level library obtained from an adapted chart. -/
def adaptedFolio : h.Folio where
  chart := χ.trans (h.splitChange e L).toHomeomorph.toOpenPartialHomeomorph
  smooth := by
    have h₁ := (mem_maximalAtlas_iff_contMDiffOn χ).mp hχ
    refine (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨?_,?_⟩
    · exact ((h.splitChange e L).contDiff.contMDiff.comp_contMDiffOn h₁.1).mono
        fun x hx => hx.1
    · exact h₁.2.comp (h.splitChange e L).symm.contDiff.contMDiff.contMDiffOn fun x hx => hx.2
  subset x hx := hU hx.1
  coordinates x hx := by
    change (h.split (h.splitChange e L (χ x))).1 = u x
    rw [split_splitChange]
    exact hL x hx.1

include hU hL in
/-- The metric of the level library in the coordinates y. -/
theorem level_form {s : ℝ} (q : level U u s) {y : F}
    (hy : L.symm (s,y) ∈ χ.target) (v w : F) :
    letI := (h.embedded s).charted
    let T := MetricCoordinates.fromAtlas
      ((h.adaptedFolio e L hχ hU hL).slice_atlas (h.embedded s) q)
    T.form (inducedField 𝓘(ℝ,Free E) I (Subtype.val : level U u s → M) g) (e y) (e v) (e w) =
      Atlas.coefficients χ g (L.symm (s,y)) (L.symm (0,v)) (L.symm (0,w)) := by
  letI := (h.embedded s).charted
  letI := (h.embedded s).manifold
  let X := h.adaptedFolio e L hχ hU hL
  let Λ := h.splitChange e L
  have hz : Λ.symm (h.split.symm (s,e y)) = L.symm (s,y) := h.splitChange_symm e L s y
  have hy' : e y ∈ (X.slice s).target := by
    refine ⟨mem_univ _,?_⟩
    change Λ.symm (h.split.symm (s,e y)) ∈ χ.target
    rwa [hz]
  dsimp only
  rw [MetricCoordinates.fromAtlas_form (X.slice_atlas (h.embedded s) q) _ hy',
    (h.embedded s).induced_in_slice g (X.slice s) q hy',SliceChart.induced_apply]
  let p := χ.symm (L.symm (s,y))
  have hp : p ∈ χ.source := χ.map_target hy
  have hpc : χ p = L.symm (s,y) := χ.right_inv hy
  have hp' : p ∈ X.chart.source := ⟨hp,mem_univ _⟩
  have hc : X.chart p = h.split.symm (s,e y) := by
    change Λ (χ p) = _
    rw [hpc,← hz,Λ.apply_symm_apply]
  have hd : fderiv ℝ (X.chart ∘ χ.symm) (χ p) = Λ := by
    have he : X.chart ∘ χ.symm =ᶠ[𝓝 (χ p)] Λ := by
      filter_upwards [χ.open_target.mem_nhds (χ.map_source hp)] with a ha
      change Λ (χ (χ.symm a)) = _
      rw [χ.right_inv ha]
    exact he.fderiv_eq.trans Λ.fderiv
  have h₁ := Atlas.coefficients_transition hχ hp X.smooth hp' g (L.symm (0,v)) (L.symm (0,w))
  have h₀ (v : F) : Λ (L.symm (0,v)) = h.split.symm (0,e v) := by
    rw [← h.splitChange_symm e L 0 v,Λ.apply_symm_apply]
  rw [hd,hc,hpc,ContinuousLinearEquiv.coe_coe,h₀,h₀] at h₁
  exact h₁.symm

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ F)
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {f : M → ℝ≥0∞}

include e hχ hU hL in
/-- The induced area of a level in an adapted chart is `√det(g_AB) dy`. -/
theorem lintegral_area_chart (hf : Measurable f) (hs : Function.support f ⊆ χ.source) (s : ℝ) :
    ∫⁻ p : level U u s, f p.val ∂h.area s =
      ∫⁻ y in {y : F | L.symm (s,y) ∈ χ.target}, f (χ.symm (L.symm (s,y))) *
        ENNReal.ofReal √(sideMatrix g χ L b (s,y)).det := by
  let X := h.adaptedFolio e L hχ hU hL
  let Λ := h.splitChange e L
  let O : Set F := {y : F | L.symm (s,y) ∈ χ.target}
  have ho : MeasurableSet O :=
    (χ.open_target.preimage (L.symm.continuous.comp
      (Continuous.prodMk_right s))).measurableSet
  by_cases hn : ∃ y : F, L.symm (s,y) ∈ χ.target
  · obtain ⟨y₀,hy₀⟩ := hn
    letI := (h.embedded s).charted
    letI := (h.embedded s).manifold
    have hm {y : F} (hy : L.symm (s,y) ∈ χ.target) : e y ∈ (X.slice s).target :=
      ⟨mem_univ _,by
        change Λ.symm (h.split.symm (s,e y)) ∈ χ.target
        rwa [h.splitChange_symm]⟩
    have hm' {y : F} (hy : e y ∈ (X.slice s).target) : L.symm (s,y) ∈ χ.target := by
      have h₁ : Λ.symm (h.split.symm (s,e y)) ∈ χ.target := hy.2
      rwa [h.splitChange_symm] at h₁
    let q : level U u s := ⟨_,(X.slice s).inverse_mem (hm hy₀)⟩
    let T := MetricCoordinates.fromAtlas (X.slice_atlas (h.embedded s) q)
    let γ := inducedField 𝓘(ℝ,Free E) I (Subtype.val : level U u s → M) g
    have hG : Measurable fun p : level U u s => f p.val := hf.comp measurable_subtype_coe
    have hu : Function.support (fun p : level U u s => f p.val) ⊆ T.target :=
      Function.support_subset_iff'.mpr fun p hp => Function.support_subset_iff'.mp hs p.val
        fun hx => hp ⟨hx,mem_univ _⟩
    refine ((h.induced s).toSmoothMetric.lintegral_volumeMeasure _ T hG hu).trans ?_
    have ht : MeasurableSet T.source := (X.slice s).target_open.measurableSet
    change _ = ∫⁻ y in O, _
    rw [← lintegral_indicator ht,← lintegral_indicator ho,
      ← e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding]
    refine lintegral_congr fun y => ?_
    by_cases hy : L.symm (s,y) ∈ χ.target
    · have hy' : e y ∈ T.source := hm hy
      rw [indicator_of_mem hy',indicator_of_mem (show y ∈ O from hy)]
      have h₁ : (T.toFun (e y)).val = χ.symm (L.symm (s,y)) := by
        refine ((X.slice s).inverseParam_apply q hy').trans ?_
        change χ.symm (Λ.symm (h.split.symm (s,e y))) = _
        rw [h.splitChange_symm]
      have h₂ : T.density (EuclideanSpace.basisFun (Fin (finrank ℝ E - 1)) ℝ) γ (e y) =
          √(sideMatrix g χ L b (s,y)).det := by
        have hp := (h.induced s).chart_gram_posDef (b.map e) T hy'
        have he : gram (T.form γ (e y)) (b.map e).toBasis = sideMatrix g χ L b (s,y) := by
          ext i k
          rw [gram_apply,OrthonormalBasis.coe_toBasis,OrthonormalBasis.map_apply,
            OrthonormalBasis.map_apply]
          exact h.level_form e L hχ hU hL q hy (b i) (b k)
        rw [MetricCoordinates.density,metricDensity_basis _ (b.map e),metricDensity,
          abs_of_pos hp.det_pos,he]
      rw [h₁,h₂]
    · rw [indicator_of_notMem (show e y ∉ T.source from fun hy' => hy (hm' hy')),
        indicator_of_notMem (show y ∉ O from hy)]
  · have h₀ (p : level U u s) : f p.val = 0 := Function.support_subset_iff'.mp hs p.val
      fun hp => hn ⟨(L (χ p.val)).2,by
        have h₁ : (s,(L (χ p.val)).2) = L (χ p.val) :=
          Prod.ext (p.property.2.symm.trans (hL _ hp).symm) rfl
        rw [h₁,L.symm_apply_apply]
        exact χ.map_source hp⟩
    have h₁ : {y : F | L.symm (s,y) ∈ χ.target} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => hn ⟨y,hy⟩
    simp only [h₀,h₁,lintegral_zero,Measure.restrict_empty,lintegral_zero_measure]

end Curvature.Coarea.RegularLevel
