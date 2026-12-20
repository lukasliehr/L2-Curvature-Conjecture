import Curvature.Geometry.Background.Calculus
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Calculus and elementary spaces for the Fourier estimates

Remark 4.3 (`st:fourier:background`), items (5g)–(5i) and (12).
Only the regularity in each statement is required, including at the
endpoints of intervals used in the fundamental theorem.
-/

open Filter MeasureTheory Set Asymptotics
open scoped ContDiff Topology

namespace Curvature.Fourier

variable {E F G B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem bilinear_derivative (P : F →L[ℝ] G →L[ℝ] B) {x : E}
    {f : E → F} {g : E → G} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => P (f y) (g y)) x v =
      P (fderiv ℝ f x v) (g x) + P (f x) (fderiv ℝ g x v) := by
  rw [(P.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv, add_apply, add_comm]
  rfl

theorem segment_increment {f : E → F} {x y : E} {C : ℝ}
    (hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z‖ ≤ C) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ :=
  GeometryBackground.mean_value (convex_segment x y) hf hb (left_mem_segment ..)
    (right_mem_segment ..)

theorem fundamental [CompleteSpace B] {a b : ℝ} (hab : a ≤ b) {v : ℝ → B}
    (hc : ContinuousOn v (Icc a b)) (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ v t)
    (hi : IntervalIntegrable (deriv v) volume a b) :
    v b - v a = ∫ t in a..b, deriv v t := by
  exact (intervalIntegral.integral_deriv_eq_sub_uIoo
    (by rwa [uIcc_of_le hab]) (by rwa [uIoo_of_le hab]) hi).symm

theorem derivative_criterion {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ U)
    (H : E → B) (L : E →L[ℝ] B) :
    (HasFDerivAt H L x ↔ (fun h => H (x + h) - H x - L h) =o[𝓝 0] fun h => h) ∧
    fderivWithin ℝ H U x = fderiv ℝ H x ∧
    (ContDiffOn ℝ 0 H U ↔ ContinuousOn H U) ∧
    (ContDiffOn ℝ ∞ H U ↔ ∀ n : ℕ, ContDiffOn ℝ n H U) :=
  ⟨hasFDerivAt_iff_isLittleO_nhds_zero, fderivWithin_of_isOpen ho hx, contDiffOn_zero,
    contDiffOn_infty⟩

theorem higher_regularity [FiniteDimensional ℝ E] {U : Set E} (ho : IsOpen U)
    {H : E → B} {n : ℕ} (hd : DifferentiableOn ℝ H U)
    (hc : ∀ v, ContDiffOn ℝ n (fun x => fderiv ℝ H x v) U) :
    ContDiffOn ℝ (n + 1 : ℕ) H U := by
  rw [Nat.cast_succ]
  refine contDiffOn_succ_of_fderiv_apply hd (by simp) fun v => (hc v).congr ?_
  intro x hx
  rw [fderivWithin_of_isOpen ho hx]

theorem finite_combinations {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {U : Set E} {H : ι → E → B} {n : ℕ∞ω} (hs : ∀ i ∈ s, ContDiffOn ℝ n (H i) U) :
    ContDiffOn ℝ n (fun x => ∑ i ∈ s, c i • H i x) U :=
  ContDiffOn.sum fun i hi => (hs i hi).const_smul _

theorem integral_radial_power {R b : ℝ} (hR : 0 < R) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (b - 1)) (Ioo 0 R) volume ∧
    (∫ t in (0 : ℝ)..R, t ^ (b - 1)) = R ^ b / b := by
  have ht : -1 < b - 1 := by linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hR.le |>.mp
    (intervalIntegral.intervalIntegrable_rpow' ht)).mono_set Ioo_subset_Icc_self, ?_⟩
  rw [integral_rpow (.inl ht), sub_add_cancel, Real.zero_rpow hb.ne', sub_zero]

theorem complete_scalars : CompleteSpace ℝ ∧ CompleteSpace ℂ := ⟨inferInstance, inferInstance⟩

theorem orthonormal_basis (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :=
  ⟨stdOrthonormalBasis ℝ V⟩

end Curvature.Fourier
