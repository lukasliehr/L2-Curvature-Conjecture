import Curvature.Introduction.Maximal.Constraints
import Curvature.Recovery.LapseStep.Energy
import Curvature.Terminal.Budget

/-!
# The lapse equation in Cartesian components

Lemma `st:classical-lapse:recovery-step`. In the identity chart of `ℝ³` the equation
`Δ_g n = n |k|²_g`, multiplied by `√(det g)`, is the divergence equation `div (q Dn) = V n` for the
matrices of the components of `g` and `k`.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Recovery.LapseStep

open Coulomb (Mat₃ fluxMap)
open Coulomb.Window (BoundedPath densityMap)
open Harmonic (metricMatrix)
open Sobolev (axis classicalGradient)
open Terminal (components)
open Terminal.Budget (chart_mem matrix_refl)
open Weighted (X)

local notation "act" => Elliptic.QuotientEnergy.act

variable {g k : BilinearField 𝓘(ℝ,X) X}

theorem components_matrix (x : X) : MetricWeights.matrix g x = components g x := by
  ext i j
  rw [MetricWeights.matrix, Chart.gram, LinearMap.BilinForm.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  rfl

theorem components_quadratic (x v : X) : v.ofLp ⬝ᵥ components g x *ᵥ v.ofLp = g x v v := by
  rw [← components_matrix]
  exact MetricWeights.quadratic g x v

theorem components_symm (hg : IsRiemannian 𝓘(ℝ,X) g) (x : X) : (components g x).IsSymm :=
  Matrix.ext fun i j => hg.symm x (axis j) (axis i)

theorem inverse_components (hg : IsRiemannian 𝓘(ℝ,X) g) (x : X) :
    Initial.inverseGram hg (p := x) Initial.basis = (components g x)⁻¹ := by
  refine congrArg Inv.inv (Matrix.ext fun i j => ?_)
  change g x (Initial.basis i) (Initial.basis j) = g x (axis i) (axis j)
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  rfl

/-- The potential is the density times the squared length of `k`. -/
theorem potential_components (hg : IsRiemannian 𝓘(ℝ,X) g) (x : X) :
    potential (components g x) (components k x) =
      densityMap (components g x) * Initial.normSq hg k x := by
  have he (i : Fin 3) : (Initial.basis i : X) = axis i := by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  rw [Initial.normSq_components hg k (p := x) Initial.basis, inverse_components hg x]
  refine congrArg (densityMap (components g x) * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl
      fun c _ => ?_)
  change _ * k x (axis i) (axis j) * k x (axis a) (axis c) = _
  rw [← he i, ← he j, ← he a, ← he c]
  rfl

theorem potential_nonneg (hg : IsRiemannian 𝓘(ℝ,X) g) (x : X) :
    0 ≤ potential (components g x) (components k x) := by
  rw [potential_components hg]
  exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

/-- The Laplacian in divergence form for the Cartesian components. -/
theorem flux_divergence (hg : IsRiemannian 𝓘(ℝ,X) g)
    (hd : ContDiff ℝ ∞ fun y => fluxMap (components g y)) {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : X) (h₀ : 0 < (components g x).det) :
    Elliptic.DifferenceQuotient.divergence
      (act (fun y => fluxMap (components g y)) (classicalGradient f)) x =
        densityMap (components g x) * Harmonic.laplacian hg f x := by
  have h₂ : ContDiff ℝ 2 f := mod_cast contDiff_infty.mp hf 2
  have h := Harmonic.laplacian_formula hg chart_mem (mem_univ x) isOpen_univ
    h₂.contMDiff.contMDiffOn (mem_univ x)
  rw [matrix_refl] at h
  have hs : √(components g x).det ≠ 0 := (Real.sqrt_pos.mpr h₀).ne'
  rw [h]
  change _ = √(components g x).det * ((√(components g x).det)⁻¹ * _)
  rw [mul_inv_cancel_left₀ hs]
  let P : X → X := act (fun y => fluxMap (components g y)) (classicalGradient f)
  have hP : ContDiff ℝ ∞ P := ((Elliptic.DifferenceQuotient.matrixAction 3).contDiff.comp
    hd).clm_apply (Elliptic.DifferenceQuotient.gradient_smooth hf)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := ((EuclideanSpace.proj i : X →L[ℝ] ℝ).hasFDerivAt.comp x
    (hP.differentiable (by simp) x).hasFDerivAt).fderiv
  have h₃ : (EuclideanSpace.proj i : X →L[ℝ] ℝ) ∘ P = fun y => √(components g y).det *
      ∑ j : Fin 3, (components g y)⁻¹ i j * fderiv ℝ f y (axis j) := by
    funext y
    rw [Finset.mul_sum]
    change ∑ j, fluxMap (components g y) i j * fderiv ℝ f y (axis j) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    change √(components g y).det * (components g y)⁻¹ i j * _ = _
    rw [mul_assoc]
  rw [h₃] at h₁
  exact (DFunLike.congr_fun h₁ (axis i)).symm

/-- A family of metrics comparable to the identity gives the array of Step 1. -/
theorem metric_array {s₀ s₁ Λ : ℝ} {l : ℕ∞} {g : ℝ → BilinearField 𝓘(ℝ,X) X} (hΛ : 1 ≤ Λ)
    (hg : ∀ t ∈ Icc s₀ s₁, IsRiemannian 𝓘(ℝ,X) (g t))
    (hc : ∀ t ∈ Icc s₀ s₁, MetricWeights.Comparable (g t) Λ)
    (hG : ∀ m, BoundedPath s₀ s₁ l m fun t => components (g t)) :
    MetricArray s₀ s₁ Λ l fun t => components (g t) where
  one_le := hΛ
  smooth := fun t ht => contDiff_infty.mpr fun m => (hG m).contDiff ht
  symm := fun t ht => components_symm (hg t ht)
  bounds := fun t ht x v => by
    rw [components_quadratic]
    exact hc t ht x v
  bounded := hG

end Curvature.Recovery.LapseStep
