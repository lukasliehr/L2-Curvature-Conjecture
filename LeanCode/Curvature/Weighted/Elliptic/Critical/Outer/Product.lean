import Curvature.Weighted.Elliptic.Critical.Outer.Basic

/-!
# Multiplication by a smooth cutoff in the Jacobi expression

For Step 3 of `sc:weighted-elliptic:scalar-critical`, expand
both ordered Hessian slots on the same representatives. Symmetry of
the inverse matrix combines the two cross terms.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.Outer

open RicciCoordinates (Mat)
open Sobolev (Gradient axis)
open Extension.Ball.Density (D₁ D₂)

def contract (B : Mat 3) (H : Gradient 3 X) := ∑ i, ∑ j, B i j * H i j

def cross (B : Mat 3) (u v : X) := ∑ i, ∑ j, B i j * (u i * v j)

def driftTerm (G : X → Mat 3) (x v : X) := ∑ i, drift G x i * v i

theorem cross_comm {B : Mat 3} (h : B.IsSymm) (u v : X) :
    cross B u v = cross B v u := by
  rw [cross,cross,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h.apply i j,mul_comm (u j)]

theorem cross_bound (B : Mat 3) (u v : X) : |cross B u v| ≤ ‖B‖ * (‖u‖ * ‖v‖) := by
  let H : Gradient 3 X := WithLp.toLp 2 fun i => u i • v
  have hh : ‖H‖ = ‖u‖ * ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Sobolev.gradient_norm_sq,mul_pow,EuclideanSpace.real_norm_sq_eq u,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      change ‖u i • v‖ ^ 2 = _
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact (scalar_contraction B H).trans_eq (by rw [hh])

theorem weak_products {Ω : Region} {η u : X → ℝ}
    (hu : LocalSobolev Ω 2 u) (hη : ContDiff ℝ ∞ η) :
    ∀ᵐ x ∂vol Ω,
      (∀ i, gradient Ω (η*u) x i = η x * gradient Ω u x i + D₁ η x i * u x) ∧
      ∀ i j, hessian Ω (η*u) x i j =
        η x * hessian Ω u x i j + D₁ η x i * gradient Ω u x j +
          D₁ η x j * gradient Ω u x i + D₂ η x i j * u x := by
  obtain ⟨_,hg,hh⟩ := (Graph.localW2_two.mpr hu).mul hη.contDiffOn
  filter_upwards [hg,hh] with x hx hy
  constructor
  · intro i
    change derivative Ω (Mixed.unitIndex i) (fun x => η x • u x) x = _
    rw [← Graph.first_axis,hx,Graph.productFirst_apply,Graph.first_axis]
    rfl
  · intro i j
    change derivative Ω (Mixed.unitIndex i + Mixed.unitIndex j) (fun x => η x • u x) x = _
    rw [← Graph.second_axis,hy,Graph.productSecond_apply,Graph.first_axis,Graph.first_axis,Graph.second_axis]
    rfl

theorem operator_product {Ω : Region} (G : X → Mat 3) (v : X → ℝ) {η u : X → ℝ}
    (hs : ∀ x ∈ Ω, (G x).IsSymm) (hu : LocalSobolev Ω 2 u) (hη : ContDiff ℝ ∞ η) :
    ∀ᵐ x ∂vol Ω, Geometric.operator Ω G v (η*u) x =
      η x * Geometric.operator Ω G v u x -
      2 * cross (G x)⁻¹ (D₁ η x) (gradient Ω u x) -
      (contract (G x)⁻¹ (D₂ η x) - driftTerm G x (D₁ η x)) * u x := by
  filter_upwards [weak_products hu hη,ae_restrict_mem Ω.isOpen.measurableSet] with x he hx
  have hg : driftTerm G x (gradient Ω (η*u) x) =
      η x * driftTerm G x (gradient Ω u x) + driftTerm G x (D₁ η x) * u x := by
    simp only [driftTerm,he.1,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hh : contract (G x)⁻¹ (hessian Ω (η*u) x) =
      η x * contract (G x)⁻¹ (hessian Ω u x) +
      cross (G x)⁻¹ (D₁ η x) (gradient Ω u x) + cross (G x)⁻¹ (gradient Ω u x) (D₁ η x) +
      contract (G x)⁻¹ (D₂ η x) * u x := by
    simp only [contract,cross,he.2,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [cross_comm (hs x hx).inv (gradient Ω u x) (D₁ η x)] at hh
  rw [Geometric.operator,Geometric.operator,laplace_drift,laplace_drift]
  change -(contract (G x)⁻¹ (hessian Ω (η*u) x) - driftTerm G x (gradient Ω (η*u) x)) +
    v x * (η x * u x) = _
  rw [hg,hh]
  unfold contract driftTerm
  ring

end Curvature.Weighted.Elliptic.Outer
