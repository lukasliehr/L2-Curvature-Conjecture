import Curvature.Geometry.RicciCoordinates.Differentiate

/-!
# The Ricci identity in arbitrary dimension and signature

Lemma 17.21, `st:harmonic-a:ricci-identity`. First commute the trace
derivative and exchange the last product. Subtracting the symmetrized
gauge derivative leaves the contracted Hessian and exactly the polynomial
of Definition 17.19.
-/

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.RicciCoordinates.Metric₂

variable {d : ℕ} {g : X d → Mat d} {Ω : Set (X d)} {x : X d}
    (hg : Metric₂ g Ω) (hx : x ∈ Ω)
include hg hx

theorem trace_part (i j : Fin d) :
    (∑ k, part i (Γ g k k j) x) = dT (g x)⁻¹ (grad g x) (hess g x) i j := by
  simp only [hg.Γ_part hx]
  exact dG_trace (hg.symm x hx).inv (hg.grad_symm hx) (hg.hess_symm hx) i j

theorem trace_part_comm (i j : Fin d) :
    (∑ k, part i (Γ g k k j) x) = ∑ k, part j (Γ g k i k) x := by
  rw [hg.trace_part hx, dT_symm _ (hg.grad_symm hx) (hg.hess_comm hx) i j,
    ← hg.trace_part hx]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : Γ g k k i =ᶠ[𝓝 x] Γ g k i k := by
    filter_upwards [hg.isOpen.mem_nhds hx] with y hy using
      G_symm (hg.grad_symm hy) _ _ _ _
  rw [part, part, he.fderiv_eq]

theorem ricci_alternate (i j : Fin d) :
    ricci g x i j =
      (∑ k, part k (Γ g k i j) x) - (∑ k, part j (Γ g k i k) x) +
      (∑ k, ∑ a, Γ g k k a x * Γ g a i j x) - (∑ k, ∑ a, Γ g k j a x * Γ g a i k x) := by
  rw [ricci, Matrix.of_apply, hg.trace_part_comm hx]
  simp only [Γ, product_exchange (g x)⁻¹ (hg.grad_symm hx) i j, crossProduct]

theorem ricci_formula (i j : Fin d) :
    ricci g x i j = -(1/2:ℝ) * (∑ a, ∑ b, (g x)⁻¹ a b * hess g x a b i j) +
      (1/2:ℝ) * (part i (gauge g j) x + part j (gauge g i) x) + Q (g x)⁻¹ (grad g x) i j := by
  rw [ricci, Matrix.of_apply, hg.trace_part hx, hg.gauge_part hx, hg.gauge_part hx,
    dT_symm _ (hg.grad_symm hx) (hg.hess_comm hx) j i, Q_apply]
  simp only [hg.Γ_part hx, Γ, product_exchange _ (hg.grad_symm hx) i j]
  have h := gauge_subtraction (g x)⁻¹ (grad g x) (hg.hess_symm hx) (hg.hess_comm hx) i j
  unfold principal at h
  unfold traceProduct
  linear_combination h

omit hg hx in
theorem quadratic_bound {g : X 3 → Mat 3} {Ω : Set (X 3)} {x : X 3}
    (hg : Metric₂ g Ω) (hx : x ∈ Ω) {l : ℝ} (hl : 0 < l)
    (hb : ∀ v : X 3, l * ‖v‖^2 ≤ v.ofLp ⬝ᵥ (g x) *ᵥ v.ofLp) :
    ‖Q (g x)⁻¹ (grad g x)‖ ≤ C_Q * (l^2)⁻¹ * jetNorm (grad g x)^2 :=
  Q_inverse_bound _ hl (hg.inv x hx) hb

end Curvature.RicciCoordinates.Metric₂
