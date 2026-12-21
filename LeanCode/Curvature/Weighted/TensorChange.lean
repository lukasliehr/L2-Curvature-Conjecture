import Curvature.Weighted.TensorChange.Inverse

/-!
# Pointwise tensor estimates for a coordinate change

Lemma 133.2. The two higher derivatives of the displacement are
the ordered first and second arrays of its Jacobian. Compare the
directional sizes before recovering the Cartesian components.

See `st:fm204-1:tensor-change`.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.TensorChange

open Harmonic.MetricChange
open Extension.Ball.Density (D₁ D₂)
open RicciCoordinates (Mat)

variable {U V : Set X} {v : X → X} {x : X} {h F : X → Mat 3}

private theorem arrays (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    D₁ (jac (id+v)) x = D₁ (jac v) x ∧ D₂ (jac (id+v)) x = D₂ (jac v) x := by
  have he : jac (id+v) =ᶠ[𝓝 x] fun y => 1 + jac v y :=
    (ho.eventually_mem hx).mono fun _ hy =>
      jac_id_add ((hv.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
  have hd : fderiv ℝ (jac (id+v)) =ᶠ[𝓝 x] fderiv ℝ (jac v) :=
    he.eventuallyEq_nhds.mono fun _ hy => hy.fderiv_eq.trans (fderiv_const_add _)
  exact ⟨congrArg Extension.Ball.Density.first hd.eq_of_nhds,
    congrArg Extension.Ball.Density.second (hd.fderiv_eq (𝕜 := ℝ))⟩

theorem pointwise (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) (hh : ContDiffOn ℝ ∞ h U)
    (hF : ContDiffOn ℝ ∞ F V) (ho' : IsOpen V) (hm : MapsTo (id+v) U V)
    (hb : ∀ x ∈ U, ‖jac v x‖ ≤ 1/4)
    (he : ∀ x ∈ U, F ((id+v : X → X) x) = ((jac (id+v) x)⁻¹)ᵀ * h x * (jac (id+v) x)⁻¹)
    {x : X} (hx : x ∈ U) :
    ‖F ((id+v : X → X) x)‖ ≤ 200000 * ‖h x‖ ∧
    ‖F ((id+v : X → X) x) - 1‖ ≤ 200000 * (‖h x - 1‖ + ‖jac v x‖) ∧
    ‖D₁ F ((id+v : X → X) x)‖ ≤ 200000 * (‖D₁ h x‖ + ‖D₁ (jac v) x‖ * ‖h x‖) ∧
    ‖D₂ F ((id+v : X → X) x)‖ ≤ 200000 * (‖D₂ h x‖ + ‖D₁ (jac v) x‖ * ‖D₁ h x‖ +
      (‖D₂ (jac v) x‖ + ‖D₁ (jac v) x‖ ^ 2) * ‖h x‖) := by
  have hY : ContDiffOn ℝ ∞ (id+v) U := contDiffOn_id.add hv
  have hj := smooth_jac ho hY
  have hd := fun y hy => (hv.contDiffAt (ho.mem_nhds (x := y) hy)).differentiableAt (by simp)
  have hi := fun y hy => invert (hd y hy) (hb y hy)
  have hc := (Bounds.of_arrays (hj.contDiffAt (ho.mem_nhds hx)) (by norm_num : (0:ℝ) ≤ 2)
    le_rfl).inv ho hx hj (fun y hy => (hi y hy).1) (hi x hx).2.2.2
  have hg := Bounds.of_arrays (hh.contDiffAt (ho.mem_nhds hx)) (by norm_num : (0:ℝ) ≤ 2) le_rfl
  have hu : F ∘ (id+v) =ᶠ[𝓝 x] fun y => ((jac (id+v) y)⁻¹)ᵀ * h y * (jac (id+v) y)⁻¹ :=
    (ho.eventually_mem hx).mono he
  have hB := ((hc.transposed.mul hg).mul hc).congr hu
  obtain ⟨h₁,h₂⟩ := hB.recover (hF.contDiffAt (ho'.mem_nhds (hm hx)))
    (hY.contDiffAt (ho.mem_nhds hx)) (hi x hx).2.1 (hi x hx).2.2.1
  obtain ⟨ha,hb'⟩ := arrays ho hv hx
  rw [ha] at h₁
  rw [ha,hb'] at h₂
  refine ⟨hB.value.trans ?_,?_,h₁.trans ?_,h₂.trans ?_⟩
  · linarith only [norm_nonneg (h x)]
  · rw [he x hx]
    exact perturbation (hd x hx) (hb x hx) _
  · linarith only [norm_nonneg (D₁ h x),mul_nonneg (norm_nonneg (D₁ (jac v) x)) (norm_nonneg (h x))]
  · have hm := norm_nonneg (h x)
    have hj' := norm_nonneg (D₁ (jac v) x)
    linarith only [norm_nonneg (D₂ h x),mul_nonneg hj' (norm_nonneg (D₁ h x)),
      mul_nonneg (norm_nonneg (D₂ (jac v) x)) hm,mul_nonneg (sq_nonneg ‖D₁ (jac v) x‖) hm]

end Curvature.Weighted.TensorChange
