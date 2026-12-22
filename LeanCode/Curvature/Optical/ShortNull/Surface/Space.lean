import Curvature.Optical.ShortNull.Half.Flat
import Curvature.Optical.ShortNull.Surface.Area

/-!
# The spaces H¹(P) and H^(1/2)(P)

Definition `st:short-null:setting` (3). The closed energy form lives on `L²(P,μ_P)`, with the
form domain of the plane in the given chart. Its resolvent, the fourth root and the norm on
the range of the fourth root are the same in every chart, because the transition of two charts
is an isometry of the planes and acts on classes as the identity of `L²(P,μ_P)`. For real
functions restrict to the real classes.
-/

open Filter MeasureTheory Set Manifold Module
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
attribute [local instance] InnerProductSpace.complexToReal

namespace Curvature.Optical.ShortNull
open Heat Heat.PlaneScalar Curvature.Interpolation
open Heat.Plane (Comparable X)

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]

namespace SurfaceChart

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ N] {g : BilinearField I N} {P : Set N}
    {C C₁ C₂ : ℝ} (S : SurfaceChart I g P C) (S₁ : SurfaceChart I g P C₁)
    (S₂ : SurfaceChart I g P C₂) {𝕂 : Type*} [RCLike 𝕂]

/-- The extended norm of `H^(1/2)(P)` for a scalar function, infinite outside the space. -/
def half (f : N → 𝕂) : ℝ≥0∞ := ShortNull.half S.plane (f ∘ S.map)

/-- The half norm does not depend on the chart. -/
theorem half_eq (f : N → 𝕂) : S₁.half f = S₂.half f := by
  rw [half,half,← (S₁.transition S₂).half,Function.comp_assoc,S₁.transition_comp]

/-- The real construction is the restriction of the complex one to real functions. -/
theorem half_complexify (f : N → ℝ) : S.half (fun q => (f q : ℂ)) = S.half f := by
  have h := ShortNull.half_complexify S.plane (f ∘ S.map)
  rwa [complexify_real] at h

variable [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

theorem half_top {f : N → 𝕂} (h : ¬MemLp f 2 S.area) : S.half f = ⊤ :=
  ShortNull.half_top S.plane (mt S.memLp_area.mpr h)

/-- Only the class for the area matters. -/
theorem half_congr {f f' : N → 𝕂} (h : f =ᵐ[S.area] f') : S.half f = S.half f' :=
  ShortNull.half_congr S.plane (S.ae_area.mp h)

variable (𝕂) in
/-- Classes on the surface in the coordinates of the chart. -/
def pull : Lp 𝕂 2 S.area ≃ₗᵢ[𝕂] Lp 𝕂 2 S.plane.μ := pullLp 𝕂 S.measurableEmbedding S.plane.μ

theorem pull_ae (u : Lp 𝕂 2 S.area) : ⇑(S.pull 𝕂 u) =ᵐ[S.plane.μ] u ∘ S.map := pullLp_ae _ u

/-- The closed scalar energy on `L²(P,μ_P)` with domain `V_P = H¹(P)`. -/
def form : ClosedForm (Lp ℂ 2 S.area) (V₀ S.plane) :=
  changePivot (ShortNull.form S.plane) (S.pull ℂ).symm

def chartIso : FormIso S.form (ShortNull.form S.plane) :=
  (pivotIso (ShortNull.form S.plane) (S.pull ℂ).symm).symm

theorem chartIso_pivot (u : Lp ℂ 2 S.area) : S.chartIso.pivot u = S.pull ℂ u := rfl

theorem half_class (u : Lp ℂ 2 S.area) : S.half ⇑u = rangeSize S.form u := by
  rw [← S.chartIso.rangeSize,chartIso_pivot,← ShortNull.half_class]
  exact (ShortNull.half_congr S.plane (S.plane.ae_iff.mp (S.pull_ae u))).symm

/-- `‖v‖²_{V_P} = ‖v‖₂² + ‖∇v‖₂²`. -/
theorem form_norm_sq (v : V₀ S.plane) : ‖v‖^2 = ‖S.form.iota v‖^2 +
    (∫ x, integrand S.plane v v x ∂S.plane.μ).re := by
  rw [ShortNull.form_norm_sq,form,changePivot_iota,(S.pull ℂ).symm.norm_map]

/-- The norm of `R_P^(1/4) h` is the norm of `h`. -/
theorem half_quarter (h : Lp ℂ 2 S.area) : S.half ⇑(S.form.quarter h) = ‖h‖ₑ := by
  rw [half_class,rangeSize_apply]

/-- `H^(1/2)(P)` is the range of `R_P^(1/4)`. -/
theorem half_finite {f : N → ℂ} :
    S.half f < ⊤ ↔ ∃ h : Lp ℂ 2 S.area, ⇑(S.form.quarter h) =ᵐ[S.area] f := by
  constructor
  · intro hf
    have hm : MemLp f 2 S.area := by
      by_contra hn
      exact hf.ne (S.half_top hn)
    rw [← S.half_congr hm.coeFn_toLp,half_class,rangeSize_finite] at hf
    obtain ⟨h,hh⟩ := hf
    exact ⟨h,hh ▸ hm.coeFn_toLp⟩
  · rintro ⟨h,hh⟩
    rw [← S.half_congr hh,half_quarter]
    exact enorm_lt_top

/-- `(1+A_P)^(1/4)`, the inverse of the injective fourth root on its range. -/
def fourthRoot : S.form.quarter.range ≃ₗ[ℂ] Lp ℂ 2 S.area :=
  (LinearEquiv.ofInjective S.form.quarter.toLinearMap S.form.quarter_injective).symm

theorem fourthRoot_apply (h : Lp ℂ 2 S.area) : S.fourthRoot ⟨S.form.quarter h,h,rfl⟩ = h :=
  (LinearEquiv.ofInjective S.form.quarter.toLinearMap S.form.quarter_injective).symm_apply_eq.mpr
    (Subtype.ext rfl)

theorem half_fourthRoot (v : S.form.quarter.range) : S.half ⇑v.val = ‖S.fourthRoot v‖ₑ := by
  obtain ⟨_,h,rfl⟩ := v
  exact (S.half_quarter h).trans (congrArg _ (S.fourthRoot_apply h).symm)

/-- The interpolation norm of `(L²(P),V_P)` for every class, including infinite norms. -/
theorem pair_size (u : Lp ℂ 2 S.area) :
    S.form.pair.size (1/2) u ^ 2 = ENNReal.ofReal (c (1/2)) * S.half ⇑u ^ 2 := by
  rw [ShortNull.pair_size,half_class]

section Change

/-- The two closed forms on `L²(P,μ_P)` are identified by the identity on classes. -/
def change : FormIso S₂.form S₁.form :=
  S₂.chartIso.trans ((S₁.transition S₂).formIso.trans S₁.chartIso.symm)

theorem change_ae (u : Lp ℂ 2 S₂.area) : ⇑((S₁.change S₂).pivot u) =ᵐ[S₁.area] u := by
  have h₁ : S₁.pull ℂ ((S₁.change S₂).pivot u) = (S₁.transition S₂).pivot (S₂.pull ℂ u) :=
    (S₁.pull ℂ).apply_symm_apply _
  have h₂ := (S₁.pull_ae ((S₁.change S₂).pivot u)).symm.trans ((Lp.ext_iff.mp h₁).trans
    (((S₁.transition S₂).pivot_ae _).trans
      ((S₁.transition S₂).preserving.quasiMeasurePreserving.ae_eq_comp (S₂.pull_ae u))))
  rw [Function.comp_assoc,S₁.transition_comp] at h₂
  exact S₁.measurableEmbedding.ae_map_iff.mpr h₂

/-- The resolvent, the fourth root and the interpolation norm are independent of the chart. -/
theorem chart_independent {u₁ : Lp ℂ 2 S₁.area} {u₂ : Lp ℂ 2 S₂.area}
    (h : ⇑u₁ =ᵐ[S₁.area] u₂) :
    ⇑(S₁.form.resolvent u₁) =ᵐ[S₁.area] S₂.form.resolvent u₂ ∧
      ⇑(S₁.form.quarter u₁) =ᵐ[S₁.area] S₂.form.quarter u₂ ∧
      S₁.form.pair.size (1/2) u₁ = S₂.form.pair.size (1/2) u₂ := by
  have he : u₁ = (S₁.change S₂).pivot u₂ := Lp.ext (h.trans (S₁.change_ae S₂ u₂).symm)
  subst he
  rw [← FormIso.resolvent,← FormIso.quarter,FormIso.pair_size]
  exact ⟨S₁.change_ae S₂ _,S₁.change_ae S₂ _,rfl⟩

end Change

section Real

/-- The fourth root of the resolvent on the real classes. -/
def realQuarter : Lp ℝ 2 S.area →L[ℝ] Lp ℝ 2 S.area :=
  ((S.pull ℝ).symm.toLinearIsometry.toContinuousLinearMap.comp
    (ShortNull.realQuarter S.plane)).comp (S.pull ℝ).toLinearIsometry.toContinuousLinearMap

theorem pull_realQuarter (h : Lp ℝ 2 S.area) :
    S.pull ℝ (S.realQuarter h) = ShortNull.realQuarter S.plane (S.pull ℝ h) :=
  (S.pull ℝ).apply_symm_apply _

theorem realQuarter_injective : Function.Injective S.realQuarter :=
  (S.pull ℝ).symm.injective.comp
    ((ShortNull.realQuarter_injective S.plane).comp (S.pull ℝ).injective)

private theorem half_pull (u : Lp ℝ 2 S.area) :
    S.half ⇑u = ShortNull.half S.plane ⇑(S.pull ℝ u) :=
  (ShortNull.half_congr S.plane (S.plane.ae_iff.mp (S.pull_ae u))).symm

theorem half_realQuarter (h : Lp ℝ 2 S.area) : S.half ⇑(S.realQuarter h) = ‖h‖ₑ := by
  rw [half_pull,pull_realQuarter,ShortNull.half_realQuarter,(S.pull ℝ).enorm_map]

/-- The real space is the range of the fourth root on the real classes. -/
theorem half_real_finite {f : N → ℝ} :
    S.half f < ⊤ ↔ ∃ h : Lp ℝ 2 S.area, ⇑(S.realQuarter h) =ᵐ[S.area] f := by
  rw [half,ShortNull.half_real_finite]
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨(S.pull ℝ).symm h,S.measurableEmbedding.ae_map_iff.mpr ?_⟩
    have he := S.pull_ae (S.realQuarter ((S.pull ℝ).symm h))
    rw [pull_realQuarter,(S.pull ℝ).apply_symm_apply] at he
    exact he.symm.trans hh
  · rintro ⟨h,hh⟩
    refine ⟨S.pull ℝ h,?_⟩
    rw [← pull_realQuarter]
    exact (S.pull_ae _).trans (S.measurableEmbedding.ae_map_iff.mp hh)

end Real
end SurfaceChart
end Curvature.Optical.ShortNull
