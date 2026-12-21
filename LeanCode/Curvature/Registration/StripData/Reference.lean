import Curvature.Registration.SignedReference
import Curvature.Registration.MatchedData
import Curvature.Registration.Scalar.Frame

/-!
# Signed reference normal coordinates

For Definition 125.10 and Lemma 125.11 the signed witness already
gives the normal product based on the correct terminal identification.
Here it is restricted only in the time direction, keeping both maps'
open representatives at the terminal face.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.UnitSlab
open Harmonic (X)
open Temporal (Leaf Model)
open Scalar (Target)
open Einstein (spacetime point spacePart)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "D" => 𝓘(ℝ,Model)
variable {terminal : Bool} (R : UnitSlab terminal)

theorem product : NormalLapse.Product (V := X) A R.g R.J R.τ R.Y :=
  R.slab.space.product R.slab.clock R.slab.cauchy_time R.ι

theorem param : Temporal.Parametrization A R.g R.J R.τ R.Y :=
  R.slab.space.parametrization R.slab.clock R.slab.cauchy_time R.ι

theorem product_label : R.param.label = R.P := by
  funext p
  obtain ⟨⟨s,x⟩,rfl⟩ := R.param.homeo.surjective p
  exact (R.param.label_map s x).trans (R.product_left s x).symm

theorem readout : Temporal.SmoothInverse A R.τ R.P ∧ ContMDiff A S ∞ R.P := by
  rw [← R.product_label]
  exact (R.slab.space.labelled_product R.slab.clock R.slab.cauchy_time R.ι).2.2.2.1 R.param

theorem Y_zero (x : X) : R.Y (0,x) = R.cap x :=
  R.slab.space.labelled_start R.slab.clock R.slab.cauchy_time R.ι x

theorem Y_time {s : ℝ} (hs : s ∈ R.J.carrier) (x : X) : R.τ (R.Y (s,x)) = s :=
  R.product.level s hs x

theorem Y_smooth : ContMDiffOn D A ∞ R.Y (R.J.carrier ×ˢ univ) := by
  have hc : ContinuousOn R.Y (R.J.carrier ×ˢ univ) := by
    apply continuousOn_iff_continuous_restrict.mpr
    let V := R.J.carrier ×ˢ (univ : Set X)
    let f (z : V) : R.J × X := (⟨z.val.1,z.property.1⟩,z.val.2)
    have h : Continuous f :=
      (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
    exact R.product.embedding.continuous.comp h
  rintro ⟨s,x⟩ hz
  let a := R.Y (s,x)
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas S ∞ X := chart_mem_maximalAtlas x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨C,hC⟩ := R.product.chart χ hχ s hz.1 x hx a (mem_extChartAt_source _)
  rw [contMDiffWithinAt_iff_target,contMDiffWithinAt_iff_contDiffWithinAt]
  refine ⟨hc _ hz,?_⟩
  have h : ContDiffAt ℝ ∞ C.f (s,x) := C.smooth.contDiffAt (C.isOpen.mem_nhds hC)
  have he : C.f =ᶠ[𝓝[R.J.carrier ×ˢ univ] (s,x)] extChartAt A a ∘ R.Y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (C.isOpen.mem_nhds hC)]
      with z h₁ h₂
    exact C.agrees z.1 h₁.1 z.2 (mem_univ _) h₂
  exact h.contDiffWithinAt.congr_of_eventuallyEq he.symm (he.eq_of_nhdsWithin hz).symm

variable (R : UnitSlab true)

/-- The relative target omits just the opposite face. -/
def coordinates : PartialEquiv R.M Target where
  toFun p := point (R.τ p) (R.P p)
  invFun z := R.Y (spacetime.symm z)
  source := {p | -1 < R.τ p}
  target := {z | z 0 ∈ Ioc (-1 : ℝ) 0}
  map_source' p hp := by
    change point (R.τ p) (R.P p) 0 ∈ Ioc (-1 : ℝ) 0
    rw [Einstein.point_time]
    exact ⟨hp,(R.slab.values p).2⟩
  map_target' z hz := by
    change -1 < R.τ (R.Y (z 0,spacePart z))
    rw [R.Y_time (show z 0 ∈ R.J.carrier from ⟨hz.1.le,hz.2⟩)]
    exact hz.1
  left_inv' p _ := by
    change R.Y (spacetime.symm (spacetime (R.τ p,R.P p))) = p
    rw [spacetime.symm_apply_apply,R.product_right]
  right_inv' z hz := by
    let s : R.J := ⟨z 0,⟨hz.1.le,hz.2⟩⟩
    change point (R.τ (R.Y (s.val,spacePart z))) (R.P (R.Y (s.val,spacePart z))) = z
    rw [R.Y_time s.property,R.product_left]
    exact Einstein.point_spacePart z

theorem coordinate_time (p : R.M) : R.coordinates.toFun p 0 = R.τ p :=
  Einstein.point_time _ _

theorem coordinate_inverse (s : ℝ) (x : X) :
    R.coordinates.invFun (point s x) = R.Y (s,x) :=
  congrArg R.Y (spacetime.symm_apply_apply (s,x))

theorem coordinate_forward : ContMDiff A D₄ ∞ R.coordinates.toFun :=
  spacetime.contDiff.contMDiff.comp (R.slab.clock_smooth.prodMk_space R.readout.2)

theorem coordinate_smooth : ContMDiffOn D₄ A ∞ R.coordinates.invFun R.coordinates.target :=
  R.Y_smooth.comp spacetime.symm.contDiff.contMDiff.contMDiffOn
    (fun _ hz => ⟨⟨hz.1.le,hz.2⟩,mem_univ _⟩)

theorem forward_germ (q a : R.M) (ha : q ∈ (extChartAt A a).source) :
    ∃ f W, ChartRepresentative A D₄ R.coordinates.toFun a (R.coordinates.toFun q) q f W := by
  let χ := chartAt X (R.P q)
  have hχ : χ ∈ maximalAtlas S ∞ X := chart_mem_maximalAtlas _
  obtain ⟨f,U,ho,hm,hf,he⟩ := R.readout.1 χ hχ q (mem_chart_source _ _) a ha
  refine ⟨spacetime ∘ f,U,ho,hm,spacetime.contDiff.comp_contDiffOn hf,?_,?_⟩
  · rw [extChartAt_model_space_eq_id]
    exact fun _ _ _ => mem_univ _
  · intro p hp hu
    rw [Function.comp_apply,(he p hp hu).2,extChartAt_model_space_eq_id]
    rfl

theorem inverse_germ {z : Target} (hz : z ∈ R.coordinates.target) (a : R.M)
    (ha : R.coordinates.invFun z ∈ (extChartAt A a).source) :
    ∃ (f : Target → Target) (W : Set Target), IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
      ∀ z' ∈ R.coordinates.target, z' ∈ W →
        R.coordinates.invFun z' ∈ (extChartAt A a).source ∧
          f z' = extChartAt A a (R.coordinates.invFun z') := by
  let χ := chartAt X (spacePart z)
  have hχ : χ ∈ maximalAtlas S ∞ X := chart_mem_maximalAtlas _
  obtain ⟨C,hC⟩ := R.product.chart χ hχ (z 0) ⟨hz.1.le,hz.2⟩ (spacePart z)
    (mem_chart_source _ _) a ha
  refine ⟨C.f ∘ spacetime.symm,spacetime.symm ⁻¹' C.D,
    C.isOpen.preimage spacetime.symm.continuous,hC,
    C.smooth.comp spacetime.symm.contDiff.contDiffOn (mapsTo_preimage _ _),?_⟩
  intro w hw h
  have h' : w 0 ∈ R.J.carrier := ⟨hw.1.le,hw.2⟩
  exact ⟨C.maps _ h' (spacePart w) (mem_univ _) h,C.agrees _ h' (spacePart w) (mem_univ _) h⟩

end Curvature.Registration.UnitSlab
