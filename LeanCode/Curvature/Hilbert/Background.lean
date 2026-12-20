import Curvature.Hilbert.Limits
import Curvature.Hilbert.Inverse
import Curvature.Hilbert.Integrability
import Curvature.Geometry.Background.Calculus
import Curvature.Analysis.Partition

/-!
# Hilbert and integration tools

Remark 6.2 (`st:hilbert-a:background`). The earlier files contain the
finite-norm Hölder inequality, dominated convergence, the strict-level
estimate, coercive inversion and the finite partition theorem.
-/

open Filter MeasureTheory TopologicalSpace Set
open scoped ENNReal InnerProductSpace Topology

namespace Curvature.Hilbert

section Spaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem closure_space (R : Submodule ℝ H) :
    (R.topologicalClosure : Set H) = closure (R : Set H) ∧ R ≤ R.topologicalClosure ∧
    CompleteSpace R.topologicalClosure ∧
    (∀ x y : R.topologicalClosure, ‖x‖ = ‖(x : H)‖ ∧
      ⟪x, y⟫_ℝ = ⟪(x : H), (y : H)⟫_ℝ) :=
  ⟨R.topologicalClosure_coe, R.le_topologicalClosure, inferInstance, fun _ _ => ⟨rfl, rfl⟩⟩

theorem riesz : ∃ R : H ≃ₗᵢ[ℝ] StrongDual ℝ H, ∀ v w, R v w = ⟪v, w⟫_ℝ :=
  ⟨InnerProductSpace.toDual ℝ H, fun _ _ => InnerProductSpace.toDual_apply_apply⟩

theorem orthogonal_closure (R : Submodule ℝ H) :
    Rᗮᗮ = R.topologicalClosure ∧ (Rᗮ = ⊥ → Dense (R : Set H)) := by
  refine ⟨R.orthogonal_orthogonal_eq_closure, fun he x => ?_⟩
  rw [← R.topologicalClosure_coe, ← R.orthogonal_orthogonal_eq_closure, he,
    Submodule.bot_orthogonal_eq_top]
  trivial

end Spaces

section Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem measurable_strong {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [PseudoMetrizableSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
    {f : X → E} (hf : Measurable f) : StronglyMeasurable f :=
  hf.stronglyMeasurable

theorem inner_L2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Lp E 2 μ) {f g : X → E} (hf : f =ᵐ[μ] u) (hg : g =ᵐ[μ] v) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) μ ∧ ⟪u, v⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ ∂μ := by
  have he : (fun x => ⟪u x, v x⟫_ℝ) =ᵐ[μ] fun x => ⟪f x, g x⟫_ℝ := by
    filter_upwards [hf, hg] with x hx hy
    rw [hx, hy]
  exact ⟨(L2.integrable_inner u v).congr he, (L2.inner_def u v).trans (integral_congr_ae he)⟩

theorem extended_holder {f g : X → ℝ} {p q r : ℝ≥0∞}
    (h : p⁻¹ + q⁻¹ = r⁻¹) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  letI : ENNReal.HolderTriple p q r := ⟨h⟩
  have he := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) hg hf
  exact he

theorem sections_right [SFinite ν] {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    (Measurable f → Measurable fun x => ∫⁻ y, f (x,y) ∂ν) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ :=
  ⟨fun h => h.lintegral_prod_right', lintegral_prod f hf⟩

theorem sections_left [SFinite μ] [SFinite ν] {f : X × Y → ℝ≥0∞}
    (hf : AEMeasurable f (μ.prod ν)) :
    (Measurable f → Measurable fun y => ∫⁻ x, f (x,y) ∂μ) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν :=
  ⟨fun h => h.lintegral_prod_left', lintegral_prod_symm f hf⟩

theorem counting [MeasurableSingletonClass X] (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂Measure.count) = ∑' x, f x := lintegral_count f

theorem extended_limits {f : ℕ → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (Monotone f → (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ) ∧
    (∫⁻ x, liminf (fun n => f n x) atTop ∂μ) ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  ⟨lintegral_iSup hf, lintegral_liminf_le hf⟩

theorem nonnegative_level {f : X → ℝ≥0∞} (hf : Measurable f) (ε : ℝ≥0∞) :
    ε * μ {x | ε ≤ f x} ≤ ∫⁻ x, f x ∂μ := mul_meas_ge_le_lintegral hf ε

theorem scalar_integrals (f g : X → ℝ) (c : ℝ) :
    (Integrable f μ → Integrable g μ → (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ) ∧
    (∫ x, c * f x ∂μ) = c * (∫ x, f x ∂μ) ∧
    (Integrable f μ → Integrable g μ → f ≤ᵐ[μ] g → (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ) ∧
    |∫ x, f x ∂μ| ≤ (∫ x, |f x| ∂μ) ∧
    (Integrable g μ → AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, |f x| ≤ g x) → Integrable f μ) :=
  ⟨fun a b => integral_add a b, integral_const_mul _ _, fun a b => integral_mono_ae a b,
    (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f),
    fun a b => a.mono' b⟩

end Measure

section Calculus

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem multilinear_derivative {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {A : E → ContinuousMultilinearMap ℝ F G} {D : E →L[ℝ] ContinuousMultilinearMap ℝ F G}
    {v : ∀ i, E → F i} {d : ∀ i, E →L[ℝ] F i} {x : E}
    (hA : HasFDerivAt A D x) (hv : ∀ i, HasFDerivAt (v i) (d i) x) :
    let w := fun i => v i x
    ∃ L : E →L[ℝ] G, HasFDerivAt (fun y => A y (fun i => v i y)) L x ∧
      ∀ u, L u = D u w + ∑ i, A x (Function.update w i (d i u)) := by
  refine ⟨_, hA.continuousMultilinearMap_apply hv, fun u => ?_⟩
  rw [add_apply, sum_apply]
  rfl

theorem derivative_of_extension {O : Set E} {f g : E → G} {D : E →L[ℝ] G} {x : E}
    (ho : IsOpen O) (hx : x ∈ O) (hf : HasFDerivWithinAt f D O x) (he : EqOn g f O) :
    HasFDerivAt g D x :=
  (hf.congr' he hx).hasFDerivAt (ho.mem_nhds hx)

theorem scalar_mean_value {f : ℝ → G} {s : Set ℝ} {x y C : ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (hd : ∀ x ∈ s, ‖deriv f x‖ ≤ C)
    (hx : x ∈ s) (hy : y ∈ s) : ‖f y - f x‖ ≤ C * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_deriv_le hf hd hx hy

end Calculus
end Curvature.Hilbert
