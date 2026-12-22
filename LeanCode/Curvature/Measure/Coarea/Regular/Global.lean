import Curvature.Measure.Coarea.Regular.Local

/-!
# Disintegration over all regular levels

Theorem 30.14 (`sc:coarea:regular-level`), countable cover and
complex integrals. The disjoint pieces lie in adapted charts. Their
integrals add on every level, including the empty levels, and in
the ambient restricted measure.
-/

open Filter MeasureTheory Set Module Manifold IsManifold TopologicalSpace
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Coarea

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace RegularLevel

variable {g : BilinearField 𝓘(ℝ,E) M} {U : Set M} {u : M → ℝ}
    (h : RegularLevel g U u)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : OrthonormalBasis ι ℝ E)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

variable [MeasurableSpace E] [BorelSpace E]

theorem disintegrate {f : M → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun s : ℝ => ∫⁻ p, f p ∂h.slice s) ∧
    (∫⁻ p in U, f p ∂h.metric.volumeMeasure a) =
      ∫⁻ s : ℝ, ∫⁻ p, f p ∂h.slice s := by
  let V := fun X : h.Folio => X.chart.source
  have hc : ⋃ X, V X = U := by
    refine le_antisymm (iUnion_subset fun X => X.subset) ?_
    intro p hp
    obtain ⟨X,hx⟩ := h.adapted hp
    exact mem_iUnion.mpr ⟨X,hx⟩
  obtain ⟨A,ha,he⟩ := isOpen_iUnion_countable V (fun X => X.chart.open_source)
  by_cases hn : A.Nonempty
  · obtain ⟨k,rfl⟩ := ha.exists_eq_range hn
    let W := fun n => V (k n)
    let B := disjointed W
    have hm (n) : MeasurableSet (B n) := MeasurableSet.disjointed
      (fun i => (k i).chart.open_source.measurableSet) n
    have hb : ⋃ n, B n = U := iUnion_disjointed.trans (by simpa [hc,W] using he)
    let G (n : ℕ) (s : ℝ) := ∫⁻ p in B n, f p ∂h.slice s
    have hg (n : ℕ) : Measurable (G n) ∧
        (∫⁻ p in B n, f p ∂h.metric.volumeMeasure a) = ∫⁻ s, G n s := by
      have hs : Function.support ((B n).indicator f) ⊆ (k n).chart.source :=
        support_indicator_subset.trans (disjointed_subset W n)
      have hi := h.local_coarea a (k n) (hf.indicator (hm n)) hs
      simp only [lintegral_indicator (hm n)] at hi
      exact hi
    have hsum (s : ℝ) : (∫⁻ p, f p ∂h.slice s) = ∑' n, G n s := by
      refine Eq.trans ?_ (lintegral_iUnion (μ := h.slice s) hm (disjoint_disjointed W) f)
      rw [hb,h.restrict_slice]
    simp_rw [hsum]
    refine ⟨Measurable.tsum (fun n => (hg n).1),?_⟩
    refine Eq.trans ?_ ((lintegral_tsum (fun n => (hg n).1.aemeasurable)).symm)
    refine Eq.trans ?_ (tsum_congr fun n => (hg n).2)
    have ht := lintegral_iUnion (μ := h.metric.volumeMeasure a) hm (disjoint_disjointed W) f
    rwa [hb] at ht
  · rw [not_nonempty_iff_eq_empty.mp hn] at he
    have hz : U = ∅ := by simpa [hc] using he.symm
    have hv (s : ℝ) : h.slice s = 0 := by
      exact (h.restrict_slice s).symm.trans ((congrArg (h.slice s).restrict hz).trans Measure.restrict_empty)
    simp only [hv,lintegral_zero_measure]
    refine ⟨measurable_const,?_⟩
    have heq : (h.metric.volumeMeasure a).restrict U = 0 :=
      (congrArg (h.metric.volumeMeasure a).restrict hz).trans Measure.restrict_empty
    rw [heq,lintegral_zero_measure,lintegral_zero]

theorem coarea {f : M → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun s : ℝ => ∫⁻ p : level U u s, f p.val *
      ENNReal.ofReal (h.lapse p.val) ∂h.area s) ∧
    (∫⁻ p in U, f p ∂h.metric.volumeMeasure a) =
      ∫⁻ s : ℝ, ∫⁻ p : level U u s, f p.val * ENNReal.ofReal (h.lapse p.val) ∂h.area s := by
  simpa only [fun s => h.lintegral_slice s hf] using h.disintegrate a hf

theorem coarea_complex {f : M → ℂ} (hf : Measurable f)
    (hi : IntegrableOn f U (h.metric.volumeMeasure a)) :
    let G := fun s : ℝ => ∫ p : level U u s, h.lapse p.val • f p.val ∂h.area s
    MeasurableSet {s | (∫⁻ p : level U u s, ‖f p.val‖ₑ *
      ENNReal.ofReal (h.lapse p.val) ∂h.area s) < ⊤} ∧
    (∀ᵐ s ∂volume, (∫⁻ p : level U u s, ‖f p.val‖ₑ *
      ENNReal.ofReal (h.lapse p.val) ∂h.area s) < ⊤) ∧
    Measurable G ∧ Integrable G volume ∧
    (∫ p in U, f p ∂h.metric.volumeMeasure a) = ∫ s, G s := by
  have hk (g : M → ℝ≥0∞) (hg : Measurable g) := (h.disintegrate a hg).1
  have hd (g : M → ℝ≥0∞) (hg : Measurable g) := (h.disintegrate a hg).2
  have hh := complex_sections hk hd hf hi
  have he (s : ℝ) : sectionIntegral h.slice f s =
      ∫ p : level U u s, h.lapse p.val • f p.val ∂h.area s :=
    (sectionIntegral_eq hf s).trans (h.integral_slice s hf)
  rw [funext he] at hh
  have hs : finiteSections h.slice f = {s | (∫⁻ p : level U u s, ‖f p.val‖ₑ *
      ENNReal.ofReal (h.lapse p.val) ∂h.area s) < ⊤} :=
    Set.ext fun s => by rw [finiteSections,mem_setOf,mem_setOf,h.lintegral_slice s hf.enorm]
  rw [hs] at hh
  exact hh

end RegularLevel
end Curvature.Coarea
