import Curvature.Geometry.Ambient
import Curvature.Geometry.Time.Ends
import Curvature.Harmonic.Chart

/-!
# Flattening charts at a smooth clock level

Definitions 137.2 and 10.47. The level is given by the zero first
coordinate. This coordinate is smooth, even when the temporal clock
itself is only C¹. At an attained end, the first coordinate points
inwards. Changes of coordinates in both directions have open extensions.

See `st:classical-assembly:setting`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

abbrev Model := ℝ × X

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

structure FlatChart (I : ModelWithCorners ℝ E H) (J : Time.Domain) (t : M → ℝ) (p : M) where
  e : PartialEquiv M Model
  mem : p ∈ e.source
  open_source : IsOpen e.source
  continuous : ContinuousOn e e.source
  continuous_inv : ContinuousOn e.symm e.target
  W : Set Model
  isOpen : IsOpen W
  target : e.target = W ∩ {y | t p ∈ J.ends → 0 ≤ y.1}
  center : (e p).1 = 0
  level : ∀ q ∈ e.source, t q = t p ↔ (e q).1 = 0
  forward : ∀ q ∈ e.source, ∀ a, q ∈ (extChartAt I a).source →
    ∃ (f : E → Model) (U : Set E), IsOpen U ∧ extChartAt I a q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ U → z ∈ e.source ∧
        f (extChartAt I a z) = e z
  inverse : ∀ q ∈ e.source, ∀ a, q ∈ (extChartAt I a).source →
    ∃ (f : Model → E) (U : Set Model), IsOpen U ∧ e q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ y ∈ e.target, y ∈ U → e.symm y ∈ (extChartAt I a).source ∧
        f y = extChartAt I a (e.symm y)

namespace FlatChart
variable {I : ModelWithCorners ℝ E H} {J : Time.Domain} {t : M → ℝ} {p q : M}
    (c : FlatChart I J t p)

theorem smooth (hq : q ∈ c.e.source) : ContMDiffAt I 𝓘(ℝ,Model) ∞ c.e q := by
  have ha := mem_extChartAt_source (I := I) q
  obtain ⟨f,U,ho,hm,hf,he⟩ := c.forward q hq q ha
  have h := (hf.contDiffAt (ho.mem_nhds hm)).contMDiffAt
  apply (h.comp q contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds' ha,
    (continuousAt_extChartAt' ha).preimage_mem_nhds (ho.mem_nhds hm)] with z hz hU
  exact (he z hz hU).2.symm

theorem derivative [IsManifold I ∞ M] {a : M} (ha : q ∈ (extChartAt I a).source)
    {f : E → Model} {U : Set E} (ho : IsOpen U) (hm : extChartAt I a q ∈ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (he : ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ U → z ∈ c.e.source ∧
      f (extChartAt I a z) = c.e z) :
    mfderiv I 𝓘(ℝ,Model) c.e q = (fderiv ℝ f (extChartAt I a q)).comp (chartD I a q) := by
  have hu : c.e =ᶠ[𝓝 q] f ∘ extChartAt I a := by
    filter_upwards [extChartAt_source_mem_nhds' ha,
      (continuousAt_extChartAt' ha).preimage_mem_nhds (ho.mem_nhds hm)] with z hz hU
    exact (he z hz hU).2.symm
  have hd := ((hf.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).mdifferentiableAt
  have hx : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) q :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  rw [hu.mfderiv_eq, mfderiv_comp _ hd hx, mfderiv_eq_fderiv]
  rfl

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- The extension of the inverse gives a genuine left inverse
on full tangent spaces, also at a face. -/
theorem invertible (hdim : Module.finrank ℝ E = 4) (hq : q ∈ c.e.source) :
    (mfderiv I 𝓘(ℝ,Model) c.e q).IsInvertible := by
  let L := mfderiv I 𝓘(ℝ,Model) c.e q
  have ha := mem_extChartAt_source (I := I) q
  obtain ⟨f,U,ho,hm,hf,he⟩ := c.inverse q hq q ha
  have hc : extChartAt I q =ᶠ[𝓝 q] f ∘ c.e := by
    filter_upwards [c.open_source.mem_nhds hq,
      (c.smooth hq).continuousAt.preimage_mem_nhds (ho.mem_nhds hm)] with z hz hU
    simpa only [Function.comp_apply, c.e.left_inv hz] using (he _ (c.e.map_source hz) hU).2.symm
  have H := hc.mfderiv_eq (I := I) (I' := 𝓘(ℝ,E))
  have hd := ((hf.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).mdifferentiableAt
  rw [mfderiv_comp _ hd ((c.smooth hq).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at H
  have hi : Function.Injective L := by
    intro v w hv
    apply (chartD_invertible I ha).injective
    rw [chartD,H]
    exact congrArg (fderiv ℝ f (c.e q)) hv
  letI := tangent_finite I q
  letI : T2Space (TangentSpace I q) := inferInstanceAs (T2Space E)
  letI : T2Space (TangentSpace 𝓘(ℝ,Model) (c.e q)) := inferInstanceAs (T2Space Model)
  letI := tangent_finite 𝓘(ℝ,Model) (c.e q)
  have hdim' : Module.finrank ℝ (TangentSpace I q) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ,Model) (c.e q)) := by
    simp [tangent_finrank, hdim, Model, X, Module.finrank_prod]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) hdim').mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem forward_invertible (hdim : Module.finrank ℝ E = 4)
    {a : M} (ha : q ∈ (extChartAt I a).source)
    {f : E → Model} {U : Set E} (ho : IsOpen U) (hm : extChartAt I a q ∈ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (he : ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ U → z ∈ c.e.source ∧
      f (extChartAt I a z) = c.e z) :
    (fderiv ℝ f (extChartAt I a q)).IsInvertible := by
  have h := c.invertible hdim (he q ha hm).1
  let L := fderiv ℝ f (extChartAt I a q)
  have heq := c.derivative ha ho hm hf he
  have hi : Function.Injective L := by
    intro u v
    obtain ⟨u,rfl⟩ := (chartD_invertible I ha).surjective u
    obtain ⟨v,rfl⟩ := (chartD_invertible I ha).surjective v
    intro huv
    exact congrArg (chartD I a q) (h.injective (by rw [heq]; exact huv))
  have hs : Function.Surjective L := by
    intro y
    obtain ⟨v,hv⟩ := h.surjective y
    exact ⟨chartD I a q v, by rw [heq] at hv; exact hv⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

end FlatChart
end Curvature.Temporal
