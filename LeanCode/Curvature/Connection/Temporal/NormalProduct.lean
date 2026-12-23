import Curvature.Connection.Connection.Traces
import Curvature.Connection.Temporal.ProductMetric

/-!
# Smooth normal products for the temporal norm estimate

Definition `st:fd040-2:normal-product`. A maximal vacuum setting with a Coulomb frame is given in
product coordinates on `[a,b] × ℝ³`. If `a < b` the coordinates take values in this closed slab and
all coefficients have local smooth extensions at the caps. If `a = b` the data are a germ, given on
an open neighbourhood of the slice `{a} × ℝ³`. All derivatives are taken within the domain of the
coordinates. They agree with those of any local extension, and an identity between smooth fields
extends from the interior to the caps.
-/

open Filter Module Set Manifold IsManifold Topology
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Connection.Temporal

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- **Definition `st:fd040-2:normal-product`.** The interval is `[a,b]` with `a ≤ b`. -/
structure NormalProduct (C : Setting I g t) (a b : ℝ) where
  le : a ≤ b
  Ω : Set Event
  domain : (a < b ∧ Ω = Icc a b ×ˢ univ) ∨ (a = b ∧ IsOpen Ω ∧ ∀ x : X, (a,x) ∈ Ω)
  chart : ProductChart C Ω
  vacuum : C.metric.Vacuum
  coulomb : C.Coulomb

/-- The derivative `∂_t` within the domain. -/
def dot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set Event) (f : Event → F)
    (z : Event) : F := fderivWithin ℝ f Ω z ((1:ℝ),(0:X))

section Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set Event} {f : Event → F}
  {s : ℝ} {x : X}

theorem dot_smooth (hf : ChartSmooth Ω f) (hu : UniqueDiffOn ℝ Ω) : ChartSmooth Ω (dot Ω f) :=
  hf.along hu (.const _)

/-- The derivative in time along any set of times over a point. -/
theorem time_has (hf : ChartSmooth Ω f) {T : Set ℝ} (hT : ∀ r ∈ T, (r,x) ∈ Ω) (hs : s ∈ T) :
    HasDerivWithinAt (fun r => f (r,x)) (dot Ω f (s,x)) T s := by
  have h : HasFDerivWithinAt (fun r : ℝ => (r,x)) (ContinuousLinearMap.inl ℝ ℝ X) T s :=
    (hasFDerivAt_prodMk_left s x).hasFDerivWithinAt
  exact ((hf.has (hT s hs)).comp s h hT).hasDerivWithinAt

/-- The spatial derivative on a leaf. -/
theorem space_has (hf : ChartSmooth Ω f) (hs : ∀ y : X, (s,y) ∈ Ω) (x : X) :
    HasFDerivAt (fun y => f (s,y))
      ((fderivWithin ℝ f Ω (s,x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) x :=
  hasFDerivWithinAt_univ.mp ((hf.has (hs x)).comp x
    (hasFDerivAt_prodMk_right s x).hasFDerivWithinAt fun y _ => hs y)

theorem space_eq (hf : ChartSmooth Ω f) (hs : ∀ y : X, (s,y) ∈ Ω) (x v : X) :
    fderiv ℝ (fun y => f (s,y)) x v = fderivWithin ℝ f Ω (s,x) ((0:ℝ),v) := by
  rw [(space_has hf hs x).fderiv]
  rfl

theorem leaf_smooth (hf : ChartSmooth Ω f) (hs : ∀ y : X, (s,y) ∈ Ω) :
    ContDiff ℝ ∞ fun y => f (s,y) :=
  contDiffOn_univ.mp (hf.smoothOn.comp (contDiff_prodMk_right s).contDiffOn fun y _ => hs y)

end Calculus

namespace NormalProduct

variable {C : Setting I g t} {a b : ℝ} (N : NormalProduct C a b)

theorem mem {s : ℝ} (hs : s ∈ Icc a b) (x : X) : (s,x) ∈ N.Ω := by
  rcases N.domain with ⟨-,h⟩ | ⟨h,-,ho⟩
  · rw [h]
    exact ⟨hs,mem_univ x⟩
  · rw [show s = a from le_antisymm (hs.2.trans h.ge) hs.1]
    exact ho x

/-- The leaves of the interval in the coordinates. -/
theorem leaf {s : ℝ} (hs : s ∈ Icc a b) : ∃ j : X → M, (∀ x, N.chart.map (j x) = (s,x)) ∧
    Level I 𝓘(ℝ,X) t s j ∧ inducedField 𝓘(ℝ,X) I j g = fun x => N.chart.h (s,x) :=
  ⟨N.chart.slice (N.mem hs),N.chart.map_slice _,N.chart.slice_level _,N.chart.slice_metric _⟩

/-- Every point of the domain is a limit of interior points. -/
theorem closure_interior : N.Ω ⊆ closure (interior N.Ω) := by
  rcases N.domain with ⟨hab,h⟩ | ⟨-,ho,-⟩
  · rw [h,interior_prod_eq,interior_univ,closure_prod_eq,interior_Icc,closure_univ,
      closure_Ioo hab.ne]
  · rw [ho.interior_eq]
    exact subset_closure

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f h : Event → F}

/-- An identity between smooth fields extends from the interior to the caps. -/
theorem extend (hf : ChartSmooth N.Ω f) (hh : ChartSmooth N.Ω h)
    (he : EqOn f h (interior N.Ω)) : EqOn f h N.Ω :=
  hf.extend_identity hh N.closure_interior he

/-- The derivatives do not depend on the extensions, and they are determined by the interior. -/
theorem derivative_unique (hf : ChartSmooth N.Ω f) :
    (∀ z ∈ N.Ω, ∀ (u : Event → F) (D : Set Event), IsOpen D → z ∈ D → ContDiffOn ℝ ∞ u D →
      EqOn u f (N.Ω ∩ D) → fderivWithin ℝ f N.Ω z = fderiv ℝ u z) ∧
    (ChartSmooth N.Ω h → EqOn f h (interior N.Ω) →
      EqOn (fderivWithin ℝ f N.Ω) (fderivWithin ℝ h N.Ω) N.Ω) :=
  ⟨fun _ hz _ _ ho hd hu he => ChartSmooth.deriv_extension N.chart.unique hz ho hd hu he,
    fun hh he => hf.deriv_unique hh N.chart.unique N.closure_interior he⟩

/-- The metric, the unit normal and the frame in the coordinates. The components of `dz` are
`E_i^α ∂_α z` and `T z = n⁻¹ ∂_t z`. -/
theorem coordinates (p : M) :
    (∀ u v, g p u v = -(N.chart.n (N.chart.map p)) ^ 2 * (N.chart.dι p u).1 * (N.chart.dι p v).1 +
      N.chart.h (N.chart.map p) (N.chart.dι p u).2 (N.chart.dι p v).2) ∧
    N.chart.dι p (normal I g t p) = ((N.chart.n (N.chart.map p))⁻¹,(0:X)) ∧
    lapse I g t p = N.chart.n (N.chart.map p) ∧
    (∀ i, N.chart.dι p (C.e i.succ p) = ((0:ℝ),N.chart.frame i (N.chart.map p))) ∧
    ∀ z : Event → ℝ, ChartSmooth N.Ω z →
      C.T (z ∘ N.chart.map) p = (N.chart.n (N.chart.map p))⁻¹ * dot N.Ω z (N.chart.map p) ∧
      ∀ i, C.d (z ∘ N.chart.map) p i =
        ∑ α, N.chart.frame i (N.chart.map p) α *
          fderivWithin ℝ z N.Ω (N.chart.map p) ((0:ℝ),Sobolev.axis α) := by
  refine ⟨fun u v => ?_,?_,N.chart.lapse_eq p,fun i => N.chart.frame_eq i p,fun z hz =>
    ⟨N.chart.T_eq hz p,fun i => ?_⟩⟩
  · rw [N.chart.pair,N.chart.form_apply]
  · rw [← N.chart.normal_eq,C.e_zero]
  · rw [N.chart.d_eq hz]
    have h := congrArg (fun v : X => fderivWithin ℝ z N.Ω (N.chart.map p) ((0:ℝ),v))
      (Sobolev.sum_coord_axis (N.chart.frame i (N.chart.map p))).symm
    refine h.trans ?_
    have hl (v : X) : fderivWithin ℝ z N.Ω (N.chart.map p) ((0:ℝ),v) =
      ((fderivWithin ℝ z N.Ω (N.chart.map p)).comp (ContinuousLinearMap.inr ℝ ℝ X)) v := rfl
    simp only [hl,map_sum,map_smul,smul_eq_mul]

end NormalProduct
end Curvature.Connection.Temporal
