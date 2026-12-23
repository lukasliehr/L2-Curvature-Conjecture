import Curvature.Optical.Buffer.Geometry
import Curvature.Optical.Buffer.PreparedSeed

/-!
# Buffers on the original prepared slab

For `st:a19-optical-buffer:original`. The increasing phase of a prepared buffer, with the same
output radius and cutoff, is a buffer input with chart constant `2`, the given seed size and frame
constant `2√2`. Field (1) of the preparation contains the chart, since a sign on both target
components is an isometry. All numerical bounds follow from `h ≤ 1/1000`.
-/

open Set Manifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)

namespace BufferSlab

variable {S Λ h : ℝ} {B : BufferSlab S Λ}

/-- The normalized chart bounds with `0 ≤ h ≤ 1/1000` give the charts of a buffer input with
constant two. -/
theorem Normalized.charts (H : B.Normalized h) (hh : h ∈ Icc (0:ℝ) (1/1000)) : B.Charts 2 := by
  obtain ⟨h0,h1⟩ := hh
  have hneg (t : ℝ) (θ : Sphere) (x v : Space) :
      ‖fderiv ℝ (fun y => -Ψ B.u t θ y) x v‖ = ‖fderiv ℝ (Ψ B.u t θ) x v‖ := by
    rw [fderiv_fun_neg,neg_apply,norm_neg]
  have hc (t) (ht : t ∈ Icc 0 S) (x) (θ : Sphere) : |B.b (t,x) θ - 1| ≤ 1/2 ∧
      ‖B.db (t,x) θ‖ ≤ 1/2 ∧ B.gramDefect (t,x) θ ≤ 1/2 := by
    have h2 := H.close t ht x θ
    have h3 := abs_nonneg (B.b (t,x) θ - 1)
    have h4 := norm_nonneg (B.db (t,x) θ)
    have h5 := B.gramDefect_nonneg (t,x) θ
    exact ⟨by linarith,by linarith,by linarith⟩
  have hG (t) (ht : t ∈ Icc 0 S) (x) (θ : Sphere) (v : planeAt θ) :
      |B.G (t,x) θ v v - ‖v‖^2| ≤ 1/2 * ‖v‖^2 := by
    have h2 := B.gramDefect_apply (t,x) θ v v
    rw [real_inner_self_eq_norm_sq,mul_assoc,← sq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (hc t ht x θ).2.2 (sq_nonneg _))
  refine ⟨one_le_two,fun t ht θ => ?_,fun t ht θ x v => ?_,fun t ht θ x v => ?_,
    fun t ht x θ => ?_,fun t ht x θ => ?_,fun t ht x θ v => ?_,fun t ht x θ v => ?_,
    fun t ht x θ ν => ?_⟩
  · obtain ⟨e,he⟩ := H.diffeo t ht θ
    refine ⟨e.trans (ContinuousLinearEquiv.neg ℝ).toDiffeomorph,fun x => ?_⟩
    change -e x = _
    rw [he,neg_neg]
  · rw [← hneg]
    refine (H.forward t ht θ x v).trans (mul_le_mul_of_nonneg_right ?_ (length_nonneg _ _ _))
    exact Real.sqrt_le_iff.mpr ⟨zero_le_two,by linarith⟩
  · rw [← hneg]
    refine (H.inverse t ht θ x v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) two_pos]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · have h2 := abs_le.mp (hc t ht x θ).1
    exact ⟨by linarith,by linarith⟩
  · linarith [(hc t ht x θ).2.1]
  · linarith [(abs_le.mp (hG t ht x θ v)).1]
  · linarith [(abs_le.mp (hG t ht x θ v)).2,sq_nonneg ‖v‖]
  · exact (H.chord t ht x θ ν).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- The alignment with a smaller error gives the one with a larger error. -/
theorem Aligned.mono {ε ε' I₀ : ℝ} (H : B.Aligned ε I₀) (hε : ε ≤ ε') : B.Aligned ε' I₀ :=
  ⟨H.nonneg,fun t ht x => (H.frame t ht x).imp fun _ hQ => ⟨hQ.1,fun θ => (hQ.2 θ).trans hε⟩,
    H.seed⟩

end BufferSlab

namespace PreparedBuffer

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : Preparation p} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀)

theorem charts : D.Charts 2 := D.normalized.charts D.h_mem

/-- The buffer input of a prepared buffer, with the same slab, phase, frame, output radius and
cutoff. The constants are `A = 2`, the given `I₀` and `C_𝒜 = 2√2`. -/
def input : BufferInput S P.par.Λ 2 I₀ (2*√2) η P.R where
  toBufferSlab := D.toBufferSlab
  charts := D.charts
  aligned := D.aligned.mono (by norm_num)
  frame := D.frame
  one_le_C := one_le_mul_of_one_le_of_one_le one_le_two (Real.one_le_sqrt.mpr one_le_two)
  eta_nonneg := D.η_nonneg
  small := D.total_le
  one_le_R := by linarith [P.R_bounds]
  ι := P.ι
  ι_smooth := P.ι_spec.1
  ι_radial := P.ι_spec.2.2.1
  ι_one := P.ι_spec.2.2.2.1
  ι_zero := P.ι_spec.2.2.2.2

@[simp] theorem input_slab : D.input.toBufferSlab = D.toBufferSlab := rfl

@[simp] theorem input_frame : D.input.frame = D.frame := rfl

@[simp] theorem input_ι : D.input.ι = P.ι := rfl

end PreparedBuffer
end Curvature.Optical.Buffer
