import Curvature.Dispersive.Rays.Regularity
import Curvature.Optical.PhaseSlab.Coefficients

/-!
# Slabs which agree on a common time domain

Two normal slabs over the time domains `J` and `J'` may have the same lapse and the same slice
metrics on a common part `I`. All derivatives of the calculus are taken within the slabs, up to
the caps. At the times of `I` they are the derivatives within `I`, so the connections, the
covariant derivatives of fields which agree on `I` and the curvatures are the same there. The same
holds for two phases which agree on `I`: the null frame, the optical coefficients, the projected
derivatives, the screen lengths and the section areas are equal at the times of `I`.
-/

open Set Filter Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Strategy.RowAgreement

open Optical
open Optical.Slab (side)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.AngularGeometry.PositivePhase

variable {I J J' : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

section Derivatives

omit [FiniteDimensional ℝ E] [ChartedSpace E M] in
/-- A function which is smooth on the slab in a chart is differentiable within the slab. -/
theorem region_differentiable {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (region J χ)) {z : ℝ × E}
    (hz : z ∈ region J χ) : DifferentiableWithinAt ℝ f (side J.carrier E) z :=
  ((hf z hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ ((isOpen_univ.prod χ.open_target).mem_nhds hz.2))

variable (h : I.carrier ⊆ J.carrier) (h' : I.carrier ⊆ J'.carrier)
include h h'

omit [FiniteDimensional ℝ E] [ChartedSpace E M] in
/-- The derivatives within two slabs of functions which agree on the common part. -/
theorem region_agree {f f' : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (region J χ))
    (hf' : ContDiffOn ℝ ∞ f' (region J' χ)) (he : EqOn f f' (region I χ)) {z : ℝ × E}
    (hz : z ∈ region I χ) : fderivWithin ℝ f (side J.carrier E) z =
      fderivWithin ℝ f' (side J'.carrier E) z := by
  have hu := side_unique I E z hz.1
  have h₁ := region_differentiable hf (z := z) ⟨⟨h hz.1.1,hz.1.2⟩,hz.2⟩
  have h₂ := region_differentiable hf' (z := z) ⟨⟨h' hz.1.1,hz.1.2⟩,hz.2⟩
  have e₁ : fderivWithin ℝ f (side I.carrier E) z = fderivWithin ℝ f (side J.carrier E) z :=
    fderivWithin_subset (prod_mono_left h) hu h₁
  have e₂ : fderivWithin ℝ f' (side I.carrier E) z = fderivWithin ℝ f' (side J'.carrier E) z :=
    fderivWithin_subset (prod_mono_left h') hu h₂
  rw [← e₁,← e₂]
  exact (region_near he hz).fderivWithin_eq (he hz)

end Derivatives

/-- Two slabs with the same lapse and slice metrics at the times of `I`. -/
structure SlabAgree (I : Time.Domain) (D : NormalSlab J E M) (D' : NormalSlab J' E M) : Prop where
  left : I.carrier ⊆ J.carrier
  right : I.carrier ⊆ J'.carrier
  lapse : ∀ t ∈ I.carrier, ∀ x, D.n (t,x) = D'.n (t,x)
  metric : ∀ t ∈ I.carrier, D.h t = D'.h t

namespace SlabAgree

variable {D : NormalSlab J E M} {D' : NormalSlab J' E M} (h : SlabAgree I D D')
include h

omit h in
theorem symm (h : SlabAgree I D D') : SlabAgree I D' D :=
  ⟨h.right,h.left,fun t ht x => (h.lapse t ht x).symm,fun t ht => (h.metric t ht).symm⟩

section Point

variable (hp : p.1 ∈ I.carrier)
include hp

theorem lapse_eq : D.n p = D'.n p := h.lapse p.1 hp p.2

theorem slice_eq : D.slice p = D'.slice p := congrFun (h.metric p.1 hp) p.2

theorem metric_eq : D.metric p = D'.metric p := by
  have h₁ : D.h p.1 p.2 = D'.h p.1 p.2 := h.slice_eq hp
  rw [NormalSlab.metric,NormalSlab.metric,h.lapse_eq hp,h₁]

theorem T_eq : D.T p = D'.T p := by rw [NormalSlab.T,NormalSlab.T,h.lapse_eq hp]

theorem length_eq (v : E) : D.length p v = D'.length p v := by
  have h₁ : D.h p.1 p.2 = D'.h p.1 p.2 := h.slice_eq hp
  rw [NormalSlab.length,NormalSlab.length,h₁]

end Point

theorem metricIn_eq : EqOn (D.metricIn χ) (D'.metricIn χ) (region I χ) := fun z hz => by
  have ht : z.1 ∈ I.carrier := hz.1.1
  have h₁ : D.lapseIn χ z = D'.lapseIn χ z := h.lapse z.1 ht _
  have h₂ : D.spatialIn χ z = D'.spatialIn χ z := by
    rw [NormalSlab.spatialIn,NormalSlab.spatialIn,h.metric z.1 ht]
  rw [NormalSlab.metricIn,NormalSlab.metricIn,h₁,h₂]

theorem ΓIn_eq (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    EqOn (D.ΓIn χ) (D'.ΓIn χ) (region I χ) := fun z hz => by
  rw [NormalSlab.ΓIn,NormalSlab.ΓIn,h.metricIn_eq hz,region_agree h.left h.right
    (PhaseSlab.smooth_metricIn hχ) (PhaseSlab.smooth_metricIn hχ) h.metricIn_eq hz]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] h in
private theorem chart_mem (hp : p.1 ∈ I.carrier) :
    ClosedData.coords (preferred (E := E) p) p ∈ region I (preferred (E := E) p) :=
  mem_region.mpr ⟨hp,(chartAt E p.2).map_source (mem_chart_source E p.2)⟩

/-- The differentials of two functions which agree on the common part. -/
theorem diff_eq {f f' : ℝ × M → F} (hf : SmoothFunction J E f) (hf' : SmoothFunction J' E f')
    (he : ∀ t ∈ I.carrier, ∀ x, f (t,x) = f' (t,x)) (hp : p.1 ∈ I.carrier) :
    (diff J f p : ℝ × E →L[ℝ] F) = diff J' f' p :=
  region_agree h.left h.right (hf _ (preferred_atlas p)) (hf' _ (preferred_atlas p))
    (fun z hz => he z.1 hz.1.1 _) (chart_mem hp)

/-- The covariant derivatives of two vector fields which agree on the common part. -/
theorem cov_eq {Y Y' : ℝ × M → ℝ × E} (hY : SmoothVector J Y) (hY' : SmoothVector J' Y')
    (he : ∀ t ∈ I.carrier, ∀ x, Y (t,x) = Y' (t,x)) (hp : p.1 ∈ I.carrier) :
    D.cov p Y = D'.cov p Y' := by
  have hχ := preferred_atlas (E := E) p
  have h₀ : EqOn (rep (preferred p) Y) (rep (preferred p) Y') (region I (preferred p)) :=
    fun z hz => congrArg (frame (preferred p) _) (he z.1 hz.1.1 _)
  have h₁ := region_agree h.left h.right (hY _ hχ) (hY' _ hχ) h₀ (chart_mem hp)
  have h₂ := h.ΓIn_eq hχ (chart_mem hp)
  have h₃ := h₀ (chart_mem hp)
  change D.covIn (preferred p) (rep (preferred p) Y) (ClosedData.coords (preferred p) p) =
    D'.covIn (preferred p) (rep (preferred p) Y') (ClosedData.coords (preferred p) p)
  rw [NormalSlab.covIn,NormalSlab.covIn,h₁,h₂,h₃]

/-- The covariant derivatives of two tensor fields which agree on the common part. -/
theorem covT_eq {r : ℕ} {T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : SmoothTensor J T)
    (hT' : SmoothTensor J' T') (he : ∀ t ∈ I.carrier, ∀ x, T (t,x) = T' (t,x))
    (hp : p.1 ∈ I.carrier) : D.covT p T = D'.covT p T' := by
  have hχ := preferred_atlas (E := E) p
  have h₀ : EqOn (repT (preferred p) T) (repT (preferred p) T') (region I (preferred p)) :=
    fun z hz => congrArg (pull (frame (preferred p) (z.1,(preferred p).symm z.2)).inverse)
      (he z.1 hz.1.1 _)
  have h₁ := region_agree h.left h.right (hT _ hχ) (hT' _ hχ) h₀ (chart_mem hp)
  have h₂ := h.ΓIn_eq hχ (chart_mem hp)
  have h₃ := h₀ (chart_mem hp)
  rw [NormalSlab.covT,NormalSlab.covT,NormalSlab.covTIn,NormalSlab.covTIn,h₁,h₂,h₃]

theorem DT_eq (hp : p.1 ∈ I.carrier) : D.cov p D.T = D'.cov p D'.T :=
  h.cov_eq D.smooth_T D'.smooth_T (fun t ht x => h.T_eq (p := (t,x)) ht) hp

/-- The second forms of the slices agree. -/
theorem k_eq (hp : p.1 ∈ I.carrier) : D.k p = D'.k p := by
  rw [NormalSlab.k,NormalSlab.k,h.metric_eq hp,h.DT_eq hp]

/-- The curvature operators agree. -/
theorem Rop_eq (hp : p.1 ∈ I.carrier) : D.Rop p = D'.Rop p := by
  have hχ := preferred_atlas (E := E) p
  have h₁ := region_agree h.left h.right (PhaseSlab.smooth_ΓIn (D := D) hχ)
    (PhaseSlab.smooth_ΓIn (D := D') hχ) (h.ΓIn_eq hχ) (chart_mem hp)
  have h₂ := h.ΓIn_eq hχ (chart_mem hp)
  rw [NormalSlab.Rop,NormalSlab.Rop,NormalSlab.RopIn,NormalSlab.RopIn,h₁,h₂]

theorem four_eq (hp : p.1 ∈ I.carrier) (X Y Z U : ℝ × E) :
    D.four p X Y Z U = D'.four p X Y Z U := by
  rw [NormalSlab.four,NormalSlab.four,h.metric_eq hp,h.Rop_eq hp]

end SlabAgree

end Curvature.Strategy.RowAgreement
