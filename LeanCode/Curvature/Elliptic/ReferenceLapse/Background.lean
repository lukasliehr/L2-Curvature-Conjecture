import Curvature.Alignment.MatrixRoots
import Curvature.Calculus.MetricSpectrum
import Curvature.Elliptic.ReferenceLapse.Background.Cutoffs
import Curvature.Measure.FiberCalculus
import Curvature.Measure.FiniteNorms
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Background for the low order bounds of the reference lapse

Remark `st:reference-lapse:low:background`, one theorem for each numbered item. The product
and superlevel bounds, the metric spectrum, the matrix roots and the fiber calculus are the
cited lemmas. The other items are the listed library facts for the function classes used by
the callers.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology NNReal Matrix
noncomputable section

namespace Curvature.Elliptic.ReferenceLapse.Background
open Sobolev (Domain axis)

section Measure

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Item (3). The integral of a product with conjugate exponents, the strict superlevel bound
and the Fatou inequality. -/
theorem integrals [NormedAddCommGroup E] :
    (∀ {p q : ℝ≥0∞} {a b : X → ℝ}, p⁻¹ + q⁻¹ = 1 → ∀ (ha : MemLp a p μ) (hb : MemLp b q μ),
      (∀ᵐ x ∂μ, 0 ≤ a x) → (∀ᵐ x ∂μ, 0 ≤ b x) →
        Integrable (a*b) μ ∧ ∫ x, a x * b x ∂μ ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖) ∧
    (∀ {p : ℝ≥0∞} {u : X → E}, 1 ≤ p → p ≠ ⊤ → ∀ (hu : MemLp u p μ) {t : ℝ}, 0 < t →
      μ {x | t < ‖u x‖} ≤ ENNReal.ofReal (t ^ (-p.toReal) * ‖hu.toLp u‖ ^ p.toReal)) ∧
    ∀ f : ℕ → X → ℝ≥0∞, (∀ j, Measurable (f j)) →
      ∫⁻ x, liminf (fun j => f j x) atTop ∂μ ≤ liminf (fun j => ∫⁻ x, f j x ∂μ) atTop :=
  ⟨FiniteNorms.integral,FiniteNorms.strict_superlevel,fun _ => lintegral_liminf_le⟩

/-- Item (4). The product estimate, its application to an array with `|w| ≤ |a||b|`, and strong
measurability of Borel real functions and finite arrays. -/
theorem products [NormedAddCommGroup E] :
    (∀ {p q r : ℝ≥0∞} {a b : X → ℝ}, p⁻¹ + q⁻¹ = r⁻¹ → ∀ (ha : MemLp a p μ) (hb : MemLp b q μ),
      ∃ h : MemLp (a*b) r μ, ‖h.toLp (a*b)‖ ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖) ∧
    (∀ {p q r : ℝ≥0∞} {a b : X → ℝ} {w : X → E}, p⁻¹ + q⁻¹ = r⁻¹ →
      ∀ (ha : MemLp a p μ) (hb : MemLp b q μ), AEStronglyMeasurable w μ →
        (∀ᵐ x ∂μ, ‖w x‖ ≤ |a x| * |b x|) →
          ∃ h : MemLp w r μ, ‖h.toLp w‖ ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖) ∧
    (∀ f : X → ℝ, Measurable f → StronglyMeasurable f) ∧
    ∀ (ι : Type) [Fintype ι] (f : X → EuclideanSpace ℝ ι), Measurable f → StronglyMeasurable f :=
  ⟨FiniteNorms.product,FiniteNorms.dominated,fun _ h => h.stronglyMeasurable,
    fun _ _ _ h => h.stronglyMeasurable⟩

/-- Item (10). Representatives of one class. -/
theorem representatives [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞}
    (u : Lp E p μ) : ∃ h : AEStronglyMeasurable (⇑u) μ, Measurable h.mk ∧ ⇑u =ᵐ[μ] h.mk :=
  ⟨Lp.aestronglyMeasurable u,AEStronglyMeasurable.measurable_mk _,AEStronglyMeasurable.ae_eq_mk _⟩

/-- Item (14). Dominated convergence. -/
theorem dominated [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : ℕ → X → E}
    {f : X → E} {B : X → ℝ} (hF : ∀ j, AEStronglyMeasurable (F j) μ) (hB : Integrable B μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, ‖F j x‖ ≤ B x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x))) :
    Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence B hF hB hb hl

end Measure

/-- Item (11). The inner product bound. The contraction of two arrays and the Hessian of a
composition are `FiberCalculus.contraction` and `FiberCalculus.hessian_comp`. -/
theorem inner_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b : V) :
    |inner ℝ a b| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b

/-- Item (13). The square root is smooth to every order at positive points. -/
theorem root_smooth {x : ℝ} (hx : 0 < x) (n : WithTop ℕ∞) : ContDiffAt ℝ n Real.sqrt x :=
  Real.contDiffAt_sqrt hx.ne'

section Matrices
open Alignment.MatrixRoots
open scoped Matrix.Norms.Frobenius

/-- Item (21). The eigenbasis and determinant of a symmetric three by three matrix. -/
theorem spectrum {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsSymm) :
    let h := Matrix.isHermitian_iff_isSymm.mpr hG
    (∀ i, G *ᵥ (h.eigenvectorBasis i).ofLp = h.eigenvalues i • (h.eigenvectorBasis i).ofLp) ∧
      G.det = ∏ i, h.eigenvalues i :=
  ⟨(MetricSpectrum.symmetric hG).1,(MetricSpectrum.symmetric hG).2.1⟩

/-- Item (21). The inverse and the density `√det G` are smooth on the positive cone. -/
theorem matrices : ContDiffOn ℝ ∞ inverse (cone 3) ∧
    ContDiffOn ℝ ∞ Alignment.MatrixRoots.density (cone 3) :=
  ⟨inverse_smooth 3,density_smooth 3⟩

end Matrices

section Calculus

variable {E₁ E₂ E₃ H₁ H₂ H₃ M₁ M₂ M₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃] [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace M₃] [ChartedSpace H₁ M₁] [ChartedSpace H₂ M₂]
    [ChartedSpace H₃ M₃] {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {I₃ : ModelWithCorners ℝ E₃ H₃}

/-- Item (22), compositions of maps of class `C^n` between manifolds with corners. -/
theorem composition {n : WithTop ℕ∞} {φ : M₂ → M₃} {ψ : M₁ → M₂} (hφ : ContMDiff I₂ I₃ n φ)
    (hψ : ContMDiff I₁ I₂ n ψ) : ContMDiff I₁ I₃ n (φ ∘ ψ) := hφ.comp hψ

/-- Item (22), compact images, products, the product rule on a line and partial derivatives. -/
theorem calculus (m : ℕ) :
    (∀ (φ : M₁ → M₂) (s K : Set M₁), ContinuousOn φ s → K ⊆ s → IsCompact K →
      IsCompact (φ '' K)) ∧
    (∀ f g : Domain m → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g → ContDiff ℝ 1 fun y => f y * g y) ∧
    (∀ (f g : ℝ → ℝ) (s : ℝ), DifferentiableAt ℝ f s → DifferentiableAt ℝ g s →
      HasDerivAt (fun s => f s * g s) (deriv f s * g s + f s * deriv g s) s) ∧
    ∀ f : Domain m → ℝ, ContDiff ℝ 1 f →
      (Continuous fun z : Domain m × Domain m => fderiv ℝ f z.1 z.2) ∧
        ∀ i, Continuous fun y => fderiv ℝ f y (axis i) :=
  ⟨fun _ _ _ hφ hs hK => hK.image_of_continuousOn (hφ.mono hs),fun _ _ => ContDiff.mul,
    fun _ _ _ hf hg => hf.hasDerivAt.mul hg.hasDerivAt,fun _ hf =>
      ⟨hf.continuous_fderiv_apply one_ne_zero,fun _ =>
        (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const⟩⟩

/-- Item (25). Real powers. -/
theorem powers : (∀ s : ℝ, 0 ≤ s → Continuous fun x : ℝ≥0 => x ^ s) ∧
    (∀ x y s : ℝ, 0 ≤ x → x ≤ y → 0 ≤ s → x ^ s ≤ y ^ s) ∧
    (∀ x y s t : ℝ, 0 ≤ x → 0 ≤ y → (x * y) ^ s = x ^ s * y ^ s ∧ x ^ (s * t) = (x ^ s) ^ t) ∧
    (∀ x s t : ℝ, 0 < x → x ^ (s + t) = x ^ s * x ^ t) ∧
    ∀ x : ℝ, 0 ≤ x → √x = x ^ (1/2:ℝ) :=
  ⟨fun _ hs => NNReal.continuous_rpow_const hs,fun _ _ _ hx hxy hs => Real.rpow_le_rpow hx hxy hs,
    fun _ _ _ _ hx hy => ⟨Real.mul_rpow hx hy,Real.rpow_mul hx _ _⟩,
    fun _ _ _ hx => Real.rpow_add hx _ _,fun _ _ => Real.sqrt_eq_rpow _⟩

end Calculus
end Curvature.Elliptic.ReferenceLapse.Background
