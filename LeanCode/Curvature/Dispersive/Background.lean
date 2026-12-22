import Curvature.Geometry.Background.Calculus
import Curvature.Sobolev.Directional
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Calculus and finite-dimensional background for dispersion

For `st:fm150-1:background` the real interval integrals are oriented.
The increment formula is scalar and includes coincident endpoints.
The inequalities for total vector integrals require no completeness.
-/

open Filter MeasureTheory Set Module
open scoped RealInnerProductSpace Interval
noncomputable section

namespace Curvature.Dispersive.Background

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ}

theorem chain {f : E → F} {g : F → G} {x : E} {A : E →L[ℝ] F} {B : F →L[ℝ] G}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B (f x)) :
    HasFDerivAt (g ∘ f) (B.comp A) x := hg.comp x hf

theorem symmetry {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  (GeometryBackground.mixed_second hf v w).2

theorem mixed {f : E → F} {U : Set E} {x : E} (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hx : x ∈ U) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
  have hh := hf.contDiffAt (ho.mem_nhds hx)
  obtain ⟨hl,he⟩ := GeometryBackground.mixed_second hh v w
  exact hl.trans (he.trans (GeometryBackground.mixed_second hh w v).1.symm)

theorem product {f g : ℝ → ℝ} {x v w : ℝ} (hf : HasDerivAt f v x) (hg : HasDerivAt g w x) :
    HasDerivAt (fun t => f t * g t) (v * g x + f x * w) x := hf.mul hg

theorem maximum {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → ℝ}
    (hk : IsCompact K) (hn : K.Nonempty) (hf : ContinuousOn f K) :
    ∃ x ∈ K, ∀ y ∈ K, f y ≤ f x := hk.exists_isMaxOn hn hf

theorem stationary {f : E → ℝ} {x : E} {A : E →L[ℝ] ℝ}
    (hx : IsLocalMax f x) (hf : HasFDerivAt f A x) : A = 0 := hx.hasFDerivAt_eq_zero hf

theorem distance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w : V) :
    ‖v-w‖^2 = ‖v‖^2 + ‖w‖^2 - 2*⟪v,w⟫ ∧ |⟪v,w⟫| ≤ ‖v‖ * ‖w‖ :=
  ⟨(norm_sub_sq_real v w).trans (by ring),abs_real_inner_le_norm _ _⟩

theorem increment {f d : ℝ → ℝ} (hc : ContinuousOn f [[a,b]])
    (hd : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt f (d t) t)
    (hi : IntervalIntegrable d volume a b) :
    (∫ t in a..b, d t) = f b - f a := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at hc
    rw [min_eq_left h,max_eq_right h] at hd
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hc hd hi
  rw [uIcc_comm,uIcc_of_le h] at hc
  rw [min_eq_right h,max_eq_left h] at hd
  rw [intervalIntegral.integral_symm,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hc hd hi.symm,neg_sub]

theorem endpoints (d : ℝ → E) (hd : ContinuousOn d [[a,b]]) :
    IntervalIntegrable d volume a b ∧ (a ≤ b →
      (∫ t in a..b, d t) = ∫ t in Ioc a b, d t ∧
      (∫ t in a..b, d t) = ∫ t in Icc a b, d t) :=
  ⟨hd.intervalIntegrable,fun h => ⟨intervalIntegral.integral_of_le h,
    (intervalIntegral.integral_of_le h).trans integral_Icc_eq_integral_Ioc.symm⟩⟩

theorem integral_bounds (d : ℝ → E) :
    ‖∫ t in a..b, d t‖ ≤ |∫ t in a..b, ‖d t‖| ∧
    (∀ C : ℝ, (∀ t ∈ Ioc (min a b) (max a b), ‖d t‖ ≤ C) →
      ‖∫ t in a..b, d t‖ ≤ C * |b-a|) ∧
    (a ≤ b → ‖∫ t in a..b, d t‖ ≤ ∫ t in a..b, ‖d t‖) :=
  ⟨intervalIntegral.norm_integral_le_abs_integral_norm,
    fun _ h => intervalIntegral.norm_integral_le_of_norm_le_const h,
    fun h => intervalIntegral.norm_integral_le_integral_norm h⟩

theorem integral_rules {u v : ℝ → ℝ} (hu : IntervalIntegrable u volume a b)
    (hv : IntervalIntegrable v volume a b) :
    (a ≤ b → (∀ t ∈ Icc a b, u t ≤ v t) → (∫ t in a..b, u t) ≤ ∫ t in a..b, v t) ∧
    (∫ t in a..b, u t + v t) = (∫ t in a..b, u t) + ∫ t in a..b, v t ∧
    (∫ t in a..b, u t - v t) = (∫ t in a..b, u t) - ∫ t in a..b, v t :=
  ⟨fun h => intervalIntegral.integral_mono_on h hu hv,
    intervalIntegral.integral_add hu hv,intervalIntegral.integral_sub hu hv⟩

theorem constants (c : ℝ) (u : ℝ → ℝ) :
    (∫ _t in a..b, c) = (b-a)*c ∧ (∫ t in a..b, c * u t) = c * ∫ t in a..b, u t :=
  ⟨intervalIntegral.integral_const c,intervalIntegral.integral_const_mul _ _⟩

theorem plane {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hd : finrank ℝ V = 3) {v : V} (hv : v ≠ 0) :
    finrank ℝ (ℝ ∙ v)ᗮ = 2 ∧ ∀ w : V, w ∈ (ℝ ∙ v)ᗮ ↔ ⟪v,w⟫ = 0 := by
  letI : Fact (finrank ℝ V = 2 + 1) := ⟨hd⟩
  exact ⟨Submodule.finrank_orthogonal_span_singleton (n := 2) hv,
    fun _ => Submodule.mem_orthogonal_singleton_iff_inner_right⟩

theorem onto {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (B : V →ₗ[ℝ] W)
    (hi : Function.Injective B) (hd : finrank ℝ V = finrank ℝ W) :
    (∃ e : V ≃ₗ[ℝ] W, e.toLinearMap = B) ∧ Function.Surjective B :=
  ⟨⟨LinearEquiv.ofInjectiveOfFinrankEq B hi hd,rfl⟩,(LinearEquiv.ofInjectiveOfFinrankEq B hi hd).surjective⟩

end Curvature.Dispersive.Background
