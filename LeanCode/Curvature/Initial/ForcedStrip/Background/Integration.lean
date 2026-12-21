import Curvature.Measure.GeometryBackground
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Interval and integration facts for angular estimates

Items (6) and (11) of `st:initial-angular:forced-strip:background`.
No uniform integrability hypothesis is needed for the nonnegative
lower-limit inequality.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.Background

theorem polarization {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] E →ₗ[ℝ] F) (hs : ∀ u v, B u v = B v u)
    (u v : E) :
    B (u+v) (u+v) = B u u + B v v + (2:ℝ) • B u v ∧
    B (u-v) (u-v) = B u u + B v v - (2:ℝ) • B u v ∧
    (4:ℝ) • B u v = B (u+v) (u+v) - B (u-v) (u-v) := by
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,hs v u]
  exact ⟨by module,by module,by module⟩

theorem fatou {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) {f : ℕ → Y → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) :
    (∫⁻ y, liminf (fun n => f n y) atTop ∂ν) ≤ liminf (fun n => ∫⁻ y, f n y ∂ν) atTop :=
  lintegral_liminf_le hf

theorem fatou_limit {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) {f : ℕ → Y → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) {g : Y → ℝ≥0∞}
    (hl : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) :
    (∫⁻ y, g y ∂ν) ≤ liminf (fun n => ∫⁻ y, f n y ∂ν) atTop := by
  simpa only [(hl _).liminf_eq] using fatou ν hf

theorem density_measurable {Y F : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup F] {f : Y → F} {ρ : Y → ℝ}
    (hf : Continuous f) (hρ : Continuous ρ) (hn : ∀ y, 0 ≤ ρ y) :
    Measurable (fun y => ENNReal.ofReal (‖f y‖^2 * ρ y)) ∧
    ∀ y, 0 ≤ ‖f y‖^2 * ρ y :=
  ⟨((hf.norm.pow 2).mul hρ).measurable.ennreal_ofReal,fun y => mul_nonneg (sq_nonneg _) (hn y)⟩

theorem increasing {D : Set ℝ} {f : ℝ → ℝ} (hc : Convex ℝ D) (hf : ContinuousOn f D)
    (hd : ∀ x ∈ interior D, 0 < deriv f x) : StrictMonoOn f D :=
  strictMonoOn_of_deriv_pos hc hf hd

theorem interval_image {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Icc (f a) (f b) ⊆ f '' Icc a b ∧ interior (Icc a b) = Ioo a b ∧
      (a = b → f '' Icc a b = {f a} ∧ StrictMonoOn f (Icc a b)) := by
  refine ⟨intermediate_value_Icc hab hf,interior_Icc,?_⟩
  rintro rfl
  rw [Icc_self,image_singleton]
  exact ⟨rfl,fun _ hx _ hy h => (h.ne (hx.trans hy.symm)).elim⟩

end Curvature.Initial.ForcedStrip.Background
