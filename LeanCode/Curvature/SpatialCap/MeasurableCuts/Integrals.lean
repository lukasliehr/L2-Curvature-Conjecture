import Curvature.SpatialCap.Setting

/-!
# Section integrals in the two spatial charts

For `st:fm193-1:measurable-cuts`, first use the whole slab, with
no spatial restriction on the integral. The sections are cut in
the original x chart, after pushing forward the plane measure.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSmooth)
open Harmonic (X)

variable {p : Parameters} {C : Cylinder p}

/-- Borel dependence on time for every nonnegative integrand. -/
def BorelFamily (ν : ℝ → Measure X) : Prop :=
  ∀ f : ChartPoint → ℝ≥0∞, Measurable f →
    Measurable (fun s : times => ∫⁻ x, f (s.val,x) ∂ν s.val)

private theorem transfer {J : Type*} [MeasurableSpace J] {f g : J → ℝ≥0∞}
    (hf : Measurable f) (he : ∀ s, f s = g s) : Measurable g :=
  (funext he) ▸ hf

theorem Cylinder.borel (C : Cylinder p) : BorelFamily C.μ := by
  intro f hf
  let j : times × X → ChartPoint := fun z => (z.1.val,z.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hρ := C.density_continuous.comp_continuous hj (fun z => ⟨z.1.property,trivial⟩)
  have hm := (hρ.measurable.ennreal_ofReal.mul (hf.comp hj.measurable)).lintegral_prod_right'
    (ν := volume)
  refine transfer hm (fun s => ?_)
  have hc : Continuous (fun x => C.ρ (s.val,x)) :=
    C.density_continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨s.property,trivial⟩)
  exact (lintegral_withDensity_eq_lintegral_mul (volume : Measure X) (g := fun x => f (s.val,x)) hc.measurable.ennreal_ofReal
    (hf.comp (measurable_const.prodMk measurable_id))).symm

theorem Face.borel (H : Face C) : BorelFamily H.area := by
  intro f hf
  let j : times × Bel.Phase.Plane → ℝ × Bel.Phase.Plane := fun z => (z.1.val,z.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hJ : MapsTo j univ Face.strip := fun z _ => ⟨z.1.property,trivial⟩
  have hw := H.weight_continuous.comp_continuous hj (fun z => hJ (mem_univ z))
  have hy := H.chart_smooth.continuousOn.comp_continuous hj (fun z => hJ (mem_univ z))
  have hm := (hw.measurable.ennreal_ofReal.mul (hf.comp hy.measurable)).lintegral_prod_right'
    (ν := volume)
  exact transfer hm fun s => (H.area_integral s.property
    (f := fun x => f (s.val,x)) (hf.comp (measurable_const.prodMk measurable_id))).symm

theorem measurable_mask {E : Type*} [MeasurableSpace E] [Zero E]
    {U : Set ChartPoint} (hU : MeasurableSet U) {f : ChartPoint → E}
    (hf : Measurable (U.restrict f)) : Measurable (U.indicator f) := by
  apply measurable_of_restrict_of_restrict_compl hU
  · have he : U.restrict (U.indicator f) = U.restrict f :=
      funext fun z => indicator_of_mem z.property _
    exact he.symm ▸ hf
  · have he : Uᶜ.restrict (U.indicator f) = fun _ => 0 :=
      funext fun z => indicator_of_notMem z.property _
    rw [he]
    exact measurable_const

namespace BorelFamily
variable {ν : ℝ → Measure X} (h : BorelFamily ν)
    {U : Set ChartPoint} (hU : MeasurableSet U) (hs : U ⊆ slab)

include h hU hs in
theorem integral {f : ChartPoint → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun s => ∫⁻ x in {x | (s,x) ∈ U}, f (s,x) ∂ν s) := by
  let g := fun s => ∫⁻ x, U.indicator f (s,x) ∂ν s
  have hm : Measurable g := by
    refine measurable_of_restrict_of_restrict_compl (s := times) measurableSet_Icc
      (h _ (hf.indicator hU)) ?_
    have he : timesᶜ.restrict g = fun _ => 0 := by
      funext s
      have hh (x : X) : (s.val,x) ∉ U := fun hx => s.property (hs hx).1
      simp only [restrict_apply,g,indicator_of_notMem (hh _),lintegral_zero]
    rw [he]
    exact measurable_const
  refine transfer hm fun s => ?_
  have h₁ := hU.preimage (measurable_const (a := s) |>.prodMk measurable_id)
  rw [← lintegral_indicator (show MeasurableSet {x | (s,x) ∈ U} from h₁)]
  refine lintegral_congr fun x => ?_
  by_cases hx : (s,x) ∈ U <;> simp [hx]

include h hU hs in
theorem measure {D : Set ChartPoint} (hD : MeasurableSet D) :
    Measurable (fun s => ((ν s).restrict {x | (s,x) ∈ U}) {x | (s,x) ∈ D}) := by
  have hm := h.integral hU hs ((measurable_const (a := (1:ℝ≥0∞))).indicator hD)
  refine transfer hm fun s => ?_
  have h₁ : MeasurableSet {x | (s,x) ∈ D} :=
    hD.preimage (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator_one h₁]
  refine lintegral_congr fun x => ?_
  by_cases hx : (s,x) ∈ D <;> simp [hx]

end BorelFamily
end Curvature.SpatialCap
