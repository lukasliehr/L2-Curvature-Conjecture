import Curvature.Measure.Coarea.NullTransport.Metric

/-!
# Integrating the two null measures in transported coordinates

Proposition 30.23(iv) (`sc:coarea:null-measures`). For a Borel
function supported in a transported chart, the two measures use the
same plane area density. Only the generator measure carries the lapse.
The formulas apply to the extended integral, also on empty domains.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.TransportedChart
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {h : NullSetting (V := V) I g J t P j u}
    [IsManifold I ∞ M] {s : ℝ} {J' : Set ℝ} {W : Set Plane}
    (X : TransportedChart h s J' W)

variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
variable [MeasurableSpace M] [BorelSpace M]
    [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {F : Sheet u s → ℝ≥0∞}

theorem slice_vanish (hF : Measurable F) (hs : Function.support F ⊆ X.target)
    {r : ℝ} (hr : r ∉ J') : (∫⁻ q, F q ∂h.sheetSection s r) = 0 := by
  by_cases ha : r ∈ J.carrier
  · let a : J := ⟨r,ha⟩
    change (∫⁻ q, F q ∂h.sheetSection s a.val) = 0
    rw [h.lintegral_sheetSection _ _ hF]
    apply (lintegral_congr (g := fun _ => 0) _).trans (lintegral_zero)
    intro x
    apply Function.support_subset_iff'.mp hs
    intro hx
    have H := X.map_target' hx
    rw [X.source_eq] at H
    have he : (X.invFun (h.sectionToSheet a s x)).1 = r :=
      (X.inverse_time hx).trans (h.toTemporalSlab.level a x.val)
    exact hr (he ▸ H.1)
  · rw [h.sheetSection_outside _ ha,lintegral_zero_measure]

variable [SecondCountableTopology M]

theorem lintegral_nuT (hF : Measurable F) (hs : Function.support F ⊆ X.target) :
    (∫⁻ q, F q ∂h.nuT s) =
      ∫⁻ r in J', ∫⁻ y in W, F (X.toFun (r,y)) * ENNReal.ofReal (X.density (r,y)) := by
  have H : Function.support (fun r => ∫⁻ q, F q ∂h.sheetSection s r) ⊆ J' :=
    Function.support_subset_iff'.mpr fun _ hr => X.slice_vanish hF hs hr
  rw [h.lintegral_nuT s hF,setLIntegral_eq_of_support_subset (H.trans X.subset),
    ← setLIntegral_eq_of_support_subset H]
  exact setLIntegral_congr_fun X.open_time.measurableSet fun r hr =>
    X.lintegral_section ⟨r,X.subset hr⟩ hr hF hs

theorem lintegral_nuL (hF : Measurable F) (hs : Function.support F ⊆ X.target) :
    (∫⁻ q, F q ∂h.nuL s) =
      ∫⁻ r in J', ∫⁻ y in W, F (X.toFun (r,y)) * ENNReal.ofReal (h.n (X.map (r,y))) *
        ENNReal.ofReal (X.density (r,y)) := by
  rw [h.lintegral_nuL s hF]
  have hm := hF.mul (h.toTemporalSlab.lapse_continuous.measurable.comp
    (measurable_subtype_coe (p := fun p => u p = s))).ennreal_ofReal
  refine X.lintegral_nuT hm ?_
  exact Function.support_subset_iff'.mpr fun p hp => by
    rw [Function.support_subset_iff'.mp hs p hp,zero_mul]

end Curvature.Coarea.TransportedChart
