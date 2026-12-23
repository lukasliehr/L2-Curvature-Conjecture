import Curvature.Analysis.Elementary.Calculus
import Curvature.Coulomb.Window.Inclusions.Metric
import Curvature.Coulomb.Window.Inclusions.Source
import Curvature.Elliptic.WindowEnergy

/-!
# The weak Poisson equation of a coordinate metric

For `st:elliptic:potential-window:normalized`. The equation is tested against real compactly
supported functions with the measure `dμ = √(det g) dx`. The density moves into the coefficient
`q = √(det g) g⁻¹` and into the source, so the equation is the coercive equation on the energy space
with a source in divergence form.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Curvature.Elliptic.WindowEnergy
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Window

open Elliptic (Test)
open Elliptic.DifferenceQuotient (coord)
open Elliptic.WindowEnergy (Energy Bounds test_gradient)
open Sobolev (axis classicalGradient)
open Weighted (X)

local notation "div" => Elliptic.DifferenceQuotient.divergence
local notation "act" => Elliptic.QuotientEnergy.act

/-- The measure `dμ = √(det g) dx`. -/
def metricMeasure (g : X → Mat₃) : Measure X := weighted volume fun x => densityMap (g x)

/-- The function `g^{pq} ∂_p B ∂_q v`. -/
def gradientPairing (g : X → Mat₃) (B : Energy) (v : X → ℝ) (x : X) : ℝ :=
  ∑ p, ∑ q, (g x)⁻¹ p q * B.gradient x p * fderiv ℝ v x (axis q)

/-- The scalar weak Poisson equation `∫ g^{pq} ∂_p B ∂_q v dμ = ∫ f v dμ` for all real compactly
supported smooth v. -/
def WeakPoisson (g : X → Mat₃) (f : X → ℝ) (B : Energy) : Prop := ∀ v : Test ⊤,
  ∫ x, gradientPairing g B v x ∂metricMeasure g = ∫ x, f x * v x ∂metricMeasure g

/-- The pairing with the density is the pairing with the coefficient `√(det g) g⁻¹`. -/
theorem density_pairing {g : X → Mat₃} {x : X} (hg : (g x).IsSymm) (B : Energy) (v : X → ℝ) :
    densityMap (g x) * gradientPairing g B v x =
      ⟪act (fun y => fluxMap (g y)) B.gradient x, classicalGradient v x⟫ := by
  have hi (p q : Fin 3) : (g x)⁻¹ p q = (g x)⁻¹ q p := by
    have h : (g x)⁻¹ᵀ = (g x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hg.eq]
    exact congrFun (congrFun h q) p
  rw [PiLp.inner_apply, gradientPairing, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h₁ : act (fun y => fluxMap (g y)) B.gradient x q =
      ∑ p, densityMap (g x) * (g x)⁻¹ q p * B.gradient x p := rfl
  rw [RCLike.inner_apply, conj_trivial, h₁, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = fderiv ℝ v x (axis q) * _
  rw [hi p q]
  ring

/-- The integral of a divergence against a test. -/
theorem divergence_test {P : X → X} (hP : ContDiff ℝ ∞ P) (φ : Test ⊤) :
    ∫ x, div P x * φ x = -∫ x, ⟪P x, classicalGradient φ x⟫ := by
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hc (f : X → ℝ) (hf : Continuous f) : Integrable fun x => f x * φ x :=
    (hf.mul hφ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hp (i : Fin 3) : ContDiff ℝ ∞ fun x => P x i :=
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp hP
  have hd (i : Fin 3) (x : X) : coord i P x i = fderiv ℝ (fun y => P y i) x (axis i) :=
    (DFunLike.congr_fun ((EuclideanSpace.proj i : X →L[ℝ] ℝ).hasFDerivAt.comp x
      (hP.differentiable (by simp) x).hasFDerivAt).fderiv (axis i)).symm
  have h₁ (i : Fin 3) : Integrable fun x => fderiv ℝ (fun y => P y i) x (axis i) * φ x :=
    hc _ ((hp i).continuous_fderiv_apply (by simp) |>.comp (continuous_id.prodMk continuous_const))
  have h₂ (i : Fin 3) : Integrable fun x => P x i * fderiv ℝ φ x (axis i) :=
    ((hp i).continuous.mul (hφ.continuous_fderiv_apply (by simp) |>.comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.fderiv_apply ℝ (axis i)).mul_left
  have h₃ (i : Fin 3) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h₁ i) (h₂ i)
    (hc _ (hp i).continuous) (fun x _ => (hp i).differentiable (by simp) x)
    fun x _ => hφ.differentiable (by simp) x
  have e₁ (x : X) : div P x * φ x =
      ∑ i, fderiv ℝ (fun y => P y i) x (axis i) * φ x := by
    rw [Elliptic.DifferenceQuotient.divergence, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hd]
  have e₂ (x : X) : ⟪P x, classicalGradient φ x⟫ = ∑ i, P x i * fderiv ℝ φ x (axis i) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  simp only [e₁, e₂]
  rw [integral_finsetSum _ fun i _ => h₁ i, integral_finsetSum _ fun i _ => h₂ i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h₃ i, neg_neg]

namespace MetricPath

variable {s₀ s₁ a b : ℝ} {g : ℝ → X → Mat₃}

theorem flux_form (h : MetricPath s₀ s₁ a b g) (hs : s₀ ≤ s₁) {t : ℝ} (ht : t ∈ Icc s₀ s₁)
    (x v : X) : a ^ (3/2:ℝ) / b * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (fluxMap (g t x)) v, v⟫ ∧
      ⟪euclideanOperator (fluxMap (g t x)) v, v⟫ ≤ b ^ (3/2:ℝ) / a * ‖v‖ ^ 2 := by
  have he : ⟪euclideanOperator (fluxMap (g t x)) v, v⟫ =
      v.ofLp ⬝ᵥ fluxMap (g t x) *ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [he]
  exact ((h.window_metric hs).2.2.2 t ht x).2.2.1 v

/-- The coefficient `√(det g) g⁻¹` is uniformly elliptic. -/
theorem flux_bounds (h : MetricPath s₀ s₁ a b g) (hs : s₀ ≤ s₁) {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    Bounds (fun x => fluxMap (g t x)) (a ^ (3/2:ℝ) / b) (b ^ (3/2:ℝ) / a) where
  measurable := (h.flux_smooth ht).continuous.aestronglyMeasurable
  positive := div_pos (Real.rpow_pos_of_pos h.lower _) (h.lower.trans_le h.order)
  order := div_le_div₀ (Real.rpow_nonneg (h.lower.le.trans h.order) _)
    (Real.rpow_le_rpow h.lower.le h.order (by norm_num)) h.lower h.order
  symmetric := .of_forall (h.flux_symm ht)
  lower := .of_forall fun x v => ((h.flux_form hs ht x v).1)
  upper := .of_forall fun x => ((h.window_metric hs).2.2.2 t ht x).2.2.2

end MetricPath
end Curvature.Coulomb.Window
