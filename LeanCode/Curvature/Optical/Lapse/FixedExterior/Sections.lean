import Curvature.Optical.Lapse.FixedExterior.Field

/-!
# The exterior operator as one Borel field

Input for `st:lapse:fixed-exterior:bound`. In every chart the components of the operator are Borel
on the closed slab. In the exterior chart the squared length is a finite sum of squared moduli of
Borel functions, and the field vanishes off the chart, so its length is Borel as well.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open AngularGeometry
open AngularGeometry.NormalSlab hiding region volume
open SlabCalculus hiding first
open Angular (Space Sphere)
open Atlas (differential)
open Buffer (coefMatrix)
open ClosedData (coords)
open Initial.Continuity (frame)
open PhaseSlab (size space size_nonneg size_eq_zero)

namespace ExteriorPhase
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold 𝓘(ℝ,Space) ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] {J : Time.Domain} {D : NormalSlab J Space M}
    {χ : OpenPartialHomeomorph M Space} {u : ℝ × M × Sphere → ℝ} {R₀ s₀ s₁ : ℝ} {q : M → ℂ}
    {h : Space → ℂ} (P : ExteriorPhase D χ u R₀)
include P

/-- The operator is a Borel section over the closed slab. -/
theorem operator_borel (hq : ∀ x, q x ≠ 0 → x ∈ χ.source) (hc : Continuous q)
    (d : AnnulusDatum s₀ s₁ h) (m r : ℕ) : BorelSection J (operator D u q m r h) := by
  intro ξ hξ v
  let Y := ↥(J.carrier ×ˢ ξ.source)
  let A : Set Y := {p | p.val.2 ∈ χ.source}
  have hp : Measurable fun p : Y => p.val.2 := measurable_snd.comp measurable_subtype_coe
  have hA : MeasurableSet A := hp χ.open_source.measurableSet
  refine measurable_of_restrict_of_restrict_compl hA ?_ ?_
  · refine P.operator_pull hq hc d m r (f := fun p : ↥A => p.val.val)
      (measurable_subtype_coe.comp measurable_subtype_coe)
      (fun p => ⟨p.val.property.1,p.property⟩)
      (X := fun p k => (NormalSlab.frame ξ p.val.val).inverse (v k)) fun k => ?_
    have hs : Measurable fun p : ↥A => (⟨p.val.val.2,p.val.property.2⟩ : ↥ξ.source) :=
      (hp.comp measurable_subtype_coe).subtype_mk
    have h1 : Measurable fun p : ↥A => ξ p.val.val.2 :=
      (continuousOn_iff_continuous_restrict.mp ξ.continuousOn).measurable.comp hs
    have h2 : Measurable fun p : ↥A => fderiv ℝ (χ ∘ ξ.symm) (ξ p.val.val.2) (v k).2 :=
      (measurable_fderiv_apply_const ℝ (χ ∘ ξ.symm) (v k).2).comp h1
    refine (congrArg Measurable (funext fun p => ?_)).mp h2
    have hx : p.val.val.2 ∈ ξ.source := p.val.property.2
    have h3 : (NormalSlab.frame ξ p.val.val).inverse (v k) =
        ((v k).1,(differential hξ hx).symm (v k).2) := by
      let e : (ℝ × Space) ≃L[ℝ] (ℝ × Space) :=
        (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (differential hξ hx)
      have h4 : NormalSlab.frame ξ p.val.val = (e : ℝ × Space →L[ℝ] ℝ × Space) := rfl
      rw [h4,ContinuousLinearMap.inverse_equiv]
      rfl
    rw [spatial_transition P.chart hξ p.property hx,h3]
    rfl
  · have h0 : (fun p : ↥Aᶜ => operator D u q m r h p.val.val fun i =>
        (NormalSlab.frame ξ p.val.val).inverse (v i)) = fun _ => 0 := funext fun p => by
      rw [operator_zero (not_not.mp fun h => p.property (hq _ h))]
      rfl
    exact (congrArg Measurable h0).mpr measurable_const

omit [IsManifold 𝓘(ℝ,Space) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The coordinates of the frame `(T,e_1,e_2,e_3)`. -/
theorem slabFrame_coords {p : ℝ × M} (hx : p.2 ∈ χ.source) (i : Fin 4) :
    mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ p.2 (slabFrame D χ p i).2 =
      (Fin.cons 0 (fun i => frame (coefMatrix (D.spatialIn χ (coords χ p))) i) :
        Fin 4 → Space) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact map_zero (differential P.chart hx)
  · exact (differential P.chart hx).apply_symm_apply _

/-- The length of the operator is a Borel function on the slab, extended by zero. -/
theorem size_borel (hq : ∀ x, q x ≠ 0 → x ∈ χ.source) (hc : Continuous q)
    (d : AnnulusDatum s₀ s₁ h) (m r : ℕ) :
    Measurable ((space J M).indicator fun p => size D p (operator D u q m r h p)) := by
  let A : Set (ℝ × M) := J.carrier ×ˢ χ.source
  have hA : MeasurableSet A :=
    (PhaseSlab.carrier_measurable J).prod χ.open_source.measurableSet
  refine measurable_of_restrict_of_restrict_compl hA ?_ ?_
  · have hm (p : ↥A) : p.val ∈ J.carrier ×ˢ χ.source := p.property
    have h1 (I : Fin r → Fin 4) : Measurable fun p : ↥A =>
        operator D u q m r h p.val fun k => slabFrame D χ p.val (I k) := by
      refine P.operator_pull hq hc d m r (f := fun p : ↥A => p.val) measurable_subtype_coe hm
        (X := fun p k => slabFrame D χ p.val (I k)) fun k => ?_
      have hs : Measurable fun p : ↥A => (⟨p.val.2,(hm p).2⟩ : ↥χ.source) :=
        (measurable_snd.comp measurable_subtype_coe).subtype_mk
      have h2 : Measurable fun p : ↥A => χ p.val.2 :=
        (continuousOn_iff_continuous_restrict.mp χ.continuousOn).measurable.comp hs
      have h3 : Measurable fun p : ↥A =>
          (⟨coords χ p.val,coords_region (hm p).1 (hm p).2⟩ : ↥(region J χ)) :=
        ((measurable_fst.comp measurable_subtype_coe).prodMk h2).subtype_mk
      have h4 (j : Fin 4) : Measurable fun z : ↥(region J χ) =>
          (Fin.cons 0 (fun i => frame (coefMatrix (D.spatialIn χ z.val)) i) : Fin 4 → Space) j := by
        refine Fin.cases measurable_const (fun i => ?_) j
        exact (continuousOn_iff_continuous_restrict.mp (P.frame_joint i).continuousOn).measurable
      refine (congrArg Measurable (funext fun p => ?_)).mp ((h4 (I k)).comp h3)
      exact (P.slabFrame_coords (hm p).2 (I k)).symm
    have h5 : Measurable fun p : ↥A => √(∑ I : Fin r → Fin 4,
        ‖operator D u q m r h p.val fun k => slabFrame D χ p.val (I k)‖ ^ 2) :=
      (Finset.measurable_sum _ fun I _ => (h1 I).norm.pow_const 2).sqrt
    refine (congrArg Measurable (funext fun p => ?_)).mp h5
    rw [← P.size_components (hm p).1 (hm p).2,Real.sqrt_sq (size_nonneg D _)]
    exact (indicator_of_mem (show p.val ∈ space J M from ⟨(hm p).1,mem_univ _⟩)
      fun p => size D p (operator D u q m r h p)).symm
  · have h0 (p : ↥Aᶜ) : (space J M).indicator
        (fun p => size D p (operator D u q m r h p)) p.val = 0 := by
      by_cases hp : p.val ∈ space J M
      · rw [indicator_of_mem hp,operator_zero (not_not.mp fun h => p.property ⟨hp.1,hq _ h⟩)]
        exact (size_eq_zero D _).mpr rfl
      · exact indicator_of_notMem hp _
    exact (congrArg Measurable (funext h0)).mpr measurable_const

end ExteriorPhase

end Curvature.Optical.Lapse.FixedExterior
