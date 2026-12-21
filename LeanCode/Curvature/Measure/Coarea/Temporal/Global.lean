import Curvature.Measure.Coarea.Temporal.Local

/-!
# Temporal coarea on the full interval

A countable adapted cover and its disjoint Borel refinement give the
identity on the interior. Restoring any included endpoints only changes
the outer integrand at finitely many times. The statements include the
empty manifold and arbitrary empty levels.

See `st:coarea:temporal-density`.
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

private theorem coarea_interior (hf : Measurable f) :
    Measurable (fun r : ℝ => ∫⁻ p in I.interior M,
      f p * ENNReal.ofReal (lapse I g t p) ∂h.slice b r) ∧
    (∫⁻ p, f p ∂h.dV a) =
      ∫⁻ r : ℝ, ∫⁻ p in I.interior M, f p * ENNReal.ofReal (lapse I g t p) ∂h.slice b r := by
  let U := fun X : TemporalChart I t (TemporalChart.split h.frame) => X.target
  have hc : ⋃ X, U X = I.interior M := by
    refine le_antisymm (iUnion_subset fun X => X.subset) ?_
    intro p hp
    obtain ⟨X,hx⟩ := temporal_chart (TemporalChart.split h.frame) hp h.clock (h.dt_surjective p)
    exact mem_iUnion.mpr ⟨X,hx⟩
  obtain ⟨A,ha,he⟩ := isOpen_iUnion_countable U (fun X => X.target_open)
  by_cases hn : A.Nonempty
  · obtain ⟨k,rfl⟩ := ha.exists_eq_range hn
    let W := fun n => U (k n)
    let B := disjointed W
    have hm (n) : MeasurableSet (B n) := MeasurableSet.disjointed
      (fun i => (k i).target_open.measurableSet) n
    have hb : ⋃ n, B n = I.interior M := iUnion_disjointed.trans (by simpa [hc,W] using he)
    let F (p) := f p * ENNReal.ofReal (lapse I g t p)
    let G (n : ℕ) (r : ℝ) := ∫⁻ p in B n, F p ∂h.slice b r
    have hg (n : ℕ) : Measurable (G n) ∧
        (∫⁻ p in B n, f p ∂h.metric.toSmoothMetric.volumeMeasure a) = ∫⁻ r, G n r := by
      have hs : Function.support ((B n).indicator f) ⊆ (k n).target :=
        support_indicator_subset.trans (disjointed_subset W n)
      have hr := (k n).measurable_section h a b (hf.indicator (hm n)) hs
      have hi := (k n).coarea h a b (hf.indicator (hm n)) hs
      have hG (r : ℝ) : (∫⁻ p, (B n).indicator f p *
          ENNReal.ofReal (lapse I g t p) ∂h.slice b r) = G n r := by
        unfold G F
        rw [← lintegral_indicator (hm n)]
        exact lintegral_congr fun p => (indicator_mul_left _ _ (fun p =>
          ENNReal.ofReal (lapse I g t p))).symm
      simp_rw [hG] at hr hi
      rw [lintegral_indicator (hm n),dV,Measure.restrict_restrict_of_subset
        ((disjointed_subset W n).trans (k n).subset)] at hi
      exact ⟨hr,hi⟩
    have hsum (r : ℝ) : (∫⁻ p in I.interior M, f p *
        ENNReal.ofReal (lapse I g t p) ∂h.slice b r) = ∑' n, G n r := by
      rw [← hb]
      exact lintegral_iUnion hm (disjoint_disjointed W) F
    simp_rw [hsum]
    refine ⟨Measurable.tsum (fun n => (hg n).1),?_⟩
    rw [dV,← hb,lintegral_iUnion hm (disjoint_disjointed W),
      lintegral_tsum (fun n => (hg n).1.aemeasurable)]
    exact tsum_congr fun n => (hg n).2
  · rw [not_nonempty_iff_eq_empty.mp hn] at he
    have hz : I.interior M = ∅ := by simpa [hc] using he.symm
    simp [dV,hz]

omit [SecondCountableTopology M] [MeasurableSpace E] [BorelSpace E] in
private theorem section_interior (hf : Measurable f) {r : ℝ}
    (hr : r ∉ J.carrier \ _root_.interior J.carrier) :
    (∫⁻ p in I.interior M, f p ∂h.slice b r) = ∫⁻ p, f p ∂h.slice b r := by
  by_cases hJ : r ∈ J.carrier
  · let s : J := ⟨r,hJ⟩
    have hc : MeasurableSet (I.interior M) := (I.isOpen_interior one_ne_zero).measurableSet
    rw [← lintegral_indicator hc,h.lintegral_slice b s (hf.indicator hc),h.lintegral_slice b s hf]
    apply lintegral_congr
    intro x
    apply indicator_of_mem
    apply (h.interior _).mpr
    rw [h.level]
    exact of_not_not fun hno => hr ⟨hJ,hno⟩
  · simp [h.slice_outside b hJ]

theorem weighted_coarea (hf : Measurable f) :
    Measurable (fun r : ℝ => ∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.slice b r) ∧
    (∫⁻ p, f p ∂h.dV a) =
      ∫⁻ r in J.carrier, ∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.slice b r := by
  obtain ⟨hm,he⟩ := h.coarea_interior a b hf
  let A := J.carrier \ _root_.interior J.carrier
  have ha : A.Finite := finite_endpoints J
  have hF : Measurable (fun p => f p * ENNReal.ofReal (lapse I g t p)) := hf.mul h.lapse_continuous.measurable.ennreal_ofReal
  constructor
  · apply measurable_of_measurable_on_compl_finite A ha
    convert hm.comp (measurable_subtype_coe (p := fun r => r ∈ Aᶜ)) using 1
    exact funext fun r => (h.section_interior b hF r.property).symm
  · rw [he,← lintegral_indicator J.connected.measurableSet]
    apply lintegral_congr_ae
    have hx : ∀ᵐ r : ℝ, r ∉ A := by simpa [ae_iff] using ha.measure_zero volume
    filter_upwards [hx] with r hr
    rw [h.section_interior b hF hr]
    by_cases hJ : r ∈ J.carrier
    · rw [indicator_of_mem hJ]
    · simp [h.slice_outside b hJ,hJ]

theorem coarea (hf : Measurable f) :
    (∫⁻ p, f p ∂h.dV a) =
      ∫⁻ r in J.carrier, ∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.slice b r :=
  (h.weighted_coarea a b hf).2

theorem unweighted_coarea (hf : Measurable f) :
    Measurable (fun r : ℝ => ∫⁻ p, f p ∂h.slice b r) ∧
    (∫⁻ p, f p * ENNReal.ofReal ((lapse I g t p)⁻¹) ∂h.dV a) =
      ∫⁻ r in J.carrier, ∫⁻ p, f p ∂h.slice b r := by
  have hc := h.weighted_coarea a b (hf.mul h.lapse_continuous.measurable.inv.ennreal_ofReal)
  have he (p : M) : f p * ENNReal.ofReal (lapse I g t p)⁻¹ *
      ENNReal.ofReal (lapse I g t p) = f p := by
    rw [mul_assoc,ENNReal.ofReal_inv_of_pos (h.lapse_pos p),ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (h.lapse_pos p)).ne' ENNReal.ofReal_ne_top,mul_one]
  simpa only [Pi.mul_apply,Pi.inv_apply,he] using hc

end Curvature.Coarea.TemporalSlab
