import Curvature.Parabolic.Background
import Curvature.Fourier.Background.Dominated
import Curvature.Geometry.HarmonicBackground.Calculus
import Curvature.Optical.Background
import Curvature.LinearAlgebra.Inertia
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Calculus for continuation on a plane

Remark 21.1 (`st:paracont-a:background`). The earlier background
results give integration, the chain and bilinear product rules,
symmetry of the mixed partials, extrema and inner product estimates.
Here the power identities retain their separate base restrictions.
-/

open Filter MeasureTheory Metric Set Matrix Module
open scoped ENNReal Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Continuation.Background
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem bounded_bilinear (B : E →ₗ[ℝ] F →ₗ[ℝ] G) {C : ℝ}
    (h : ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖) :
    ∃ L : E →L[ℝ] F →L[ℝ] G, (∀ u v, L u v = B u v) ∧ ‖L‖ ≤ max C 0 ∧
      ∀ u, ‖L u‖ ≤ max C 0 * ‖u‖ := by
  let L := B.mkContinuous₂ C h
  have hn : ‖L‖ ≤ max C 0 := B.mkContinuous₂_norm_le' h
  exact ⟨L,fun _ _ => rfl,hn,fun u => (L.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))⟩

theorem quotient {c d : ℝ → ℝ} {a b x : ℝ} (hc : HasDerivAt c a x)
    (hd : HasDerivAt d b x) (hne : d x ≠ 0) :
    HasDerivAt (fun t => c t / d t) ((a*d x-c x*b)/(d x)^2) x :=
  hc.div hd hne

theorem scalar_calculus {n : ℕ∞ω} {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun u => f u * g u) x ∧
      (g x ≠ 0 → ContDiffAt ℝ n (fun u => f u / g u) x) :=
  ⟨hf.mul hg,hf.div hg⟩

theorem smooth_power {x : ℝ} (hx : 0 < x) (r : ℝ) :
    ContDiffAt ℝ ∞ (fun t : ℝ => t^r) x ∧
      HasDerivAt (fun t : ℝ => t^r) (r*x^(r-1)) x :=
  ⟨Real.contDiffAt_rpow_const_of_ne hx.ne',Real.hasDerivAt_rpow_const (.inl hx.ne')⟩

theorem positive_powers {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r s : ℝ) :
    x^(r+s) = x^r * x^s ∧ (x^r)^s = x^(r*s) ∧
      (x/y)^r = x^r / y^r ∧ x^(-r) = 1 / x^r :=
  ⟨Real.rpow_add hx _ _,(Real.rpow_mul hx.le _ _).symm,Real.div_rpow hx.le hy.le _,
    by rw [Real.rpow_neg hx.le,one_div]⟩

theorem nonnegative_powers {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (x*y)^r = x^r * y^r ∧ (x ≤ y → x^r ≤ y^r) ∧
      Continuous (fun t : ℝ => t^r) ∧
      ENNReal.ofReal (x^r) = ENNReal.ofReal x ^ r :=
  ⟨Real.mul_rpow hx hy,fun h => Real.rpow_le_rpow hx h hr,Real.continuous_rpow_const hr,
    (ENNReal.ofReal_rpow_of_nonneg hx hr).symm⟩

theorem product_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℝ) :
    (x*y)^r = x^r * y^r := Real.mul_rpow hx hy

theorem cauchy {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i*b i)^2 ≤ (∑ i ∈ s, (a i)^2)*(∑ i ∈ s, (b i)^2) :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem compact_products [FiniteDimensional ℝ E] (a b : ℝ) (x : E) (r : ℝ) :
    IsCompact (Icc a b) ∧ IsCompact (closedBall x r) ∧
      IsCompact (Icc a b ×ˢ closedBall x r) :=
  ⟨isCompact_Icc,isCompact_closedBall _ _,isCompact_Icc.prod (isCompact_closedBall _ _)⟩

theorem eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : A.IsSymm) :
    let H := Matrix.isHermitian_iff_isSymm.mpr h
    let e := H.eigenvectorBasis
    (∀ i, A *ᵥ (e i).ofLp = H.eigenvalues i • (e i).ofLp) ∧
      (∀ i, (e i).ofLp ⬝ᵥ A *ᵥ (e i).ofLp = H.eigenvalues i) ∧
      (A.PosDef → ∀ i, 0 < H.eigenvalues i) := by
  intro H e
  refine ⟨H.mulVec_eigenvectorBasis,?_,fun hA => hA.eigenvalues_pos⟩
  intro i
  rw [H.mulVec_eigenvectorBasis,dotProduct_smul,← Symmetric.inner_eq_dot,
    real_inner_self_eq_norm_sq,H.eigenvectorBasis.norm_eq_one,one_pow,smul_eq_mul,mul_one]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem finite_nonnegative {u : X → ℝ} (hm : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (h : (∫⁻ x, ENNReal.ofReal (u x) ∂μ) < ⊤) :
    StronglyMeasurable u ∧ Integrable u μ ∧
      (∫ x, u x ∂μ) = (∫⁻ x, ENNReal.ofReal (u x) ∂μ).toReal := by
  refine ⟨hm.stronglyMeasurable,integrable_iff.mpr ⟨hm.aestronglyMeasurable,?_⟩,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hp) hm.aestronglyMeasurable⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hp _)] using h

theorem embed_nonnegative {u : X → ℝ} (hu : Integrable u μ) (hp : ∀ x, 0 ≤ u x) :
    ENNReal.ofReal (∫ x, u x ∂μ) = ∫⁻ x, ENNReal.ofReal (u x) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal hu (.of_forall hp)

end Curvature.Parabolic.Continuation.Background
