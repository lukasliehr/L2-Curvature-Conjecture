import Curvature.Optical.MassiveShear.Endpoint.Band

/-!
# Testing the shifted inverse

For `st:fd116-2:transverse`. A bound of a square integrable input against compact smooth sections in
the graph norm extends to the closed domain. It gives a bound of the shifted inverse in `L²`, since
the adjoint of the inverse is the inverse with the opposite sign.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear.Transverse

open Massive (Small Area)
open Massive.Graph (Models graphCost graphCost_one Conclusion)
open Sharp (X)
open Sobolev (Gradient)

attribute [local instance] InnerProductSpace.complexToReal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A compact smooth section with its element of the graph space. -/
structure Tests (D : Massive.Block W) (P : Massive.Plane) (φ : X → W) (u : D.gradGraph P) :
    Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  value : ⇑(D.include₁ P u) =ᵐ[P.area] φ

/-- A bound on compact smooth sections extends to the closed domain. -/
theorem Tests.extend {D : Massive.Block W} {P : Massive.Plane} {z : Area P W} {c : ℝ}
    (h : ∀ φ u, Tests D P φ u → ‖⟪z,D.include₁ P u⟫_ℂ‖ ≤ c * ‖u‖) (u : D.gradGraph P) :
    ‖⟪z,D.include₁ P u⟫_ℂ‖ ≤ c * ‖u‖ := by
  let p := WithLp.fstL 2 ℂ (Area P W) (Area P (Gradient 2 W))
  have hc : IsClosed {w | ‖⟪z,p w⟫_ℂ‖ ≤ c * ‖w‖} :=
    isClosed_le (continuous_const.inner p.continuous).norm (continuous_const.mul continuous_norm)
  have hs : (D.compactGrad P : Set _) ⊆ {w | ‖⟪z,p w⟫_ℂ‖ ≤ c * ‖w‖} := by
    intro w hw
    obtain ⟨φ,hφ,kφ,e₁,e₂⟩ := hw
    exact h φ ⟨w,subset_closure ⟨φ,hφ,kφ,e₁,e₂⟩⟩ ⟨hφ,kφ,e₁⟩
  exact closure_minimal hs hc u.property

variable [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C : ℝ} {D : Massive.Block W}
    {P : Small C₀ h η} {M : Models D P C} {hd : D.Clifford}

/-- The bound of the shifted inverse by testing its input. -/
theorem inverse_le (hM : Conclusion M hd) {c : ℝ} {z : Area P.toPlane W}
    (h : ∀ φ u, Tests D P.toPlane φ u → ‖⟪z,D.include₁ P.toPlane u⟫_ℂ‖ ≤ c * ‖u‖)
    (hc : 0 ≤ c) : ‖M.pivotInverse M.plus z‖ ≤ c * graphCost C := by
  set w := M.pivotInverse M.plus z with hw
  have h₁ : ⟪z,M.pivotInverse M.minus w⟫_ℂ = ⟪w,w⟫_ℂ := by
    rw [← hM.adjoint,ContinuousLinearMap.adjoint_inner_right,hw]
  have h₂ : ‖⟪z,M.pivotInverse M.minus w⟫_ℂ‖ ≤ c * ‖M.inverse M.minus w‖ :=
    Tests.extend h (M.inverse M.minus w)
  rw [h₁,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (hM.inverse M.minus w).2 hc)
  rcases (norm_nonneg w).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact mul_nonneg hc (zero_le_one.trans graphCost_one)
  · refine le_of_mul_le_mul_right ?_ h₀
    calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq _).symm
      _ ≤ c * graphCost C * ‖w‖ := h₃.trans_eq (mul_assoc _ _ _).symm

end Curvature.Optical.MassiveShear.Transverse
