import Curvature.Optical.ParallelFrame.Covariant.Lengths
import Curvature.Sharp.Frame.Omega

/-!
# Rotation components and the length of the spatial frame derivative

For `st:fd096-1:frame-covariant`, the skew connection matrix of
an orthonormal pair has just one independent entry. The rotation
one-form is defined by the actual spatial covariant derivative.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X)
open Sharp.Frame (basis SlabField frameLength)
open Tensor (oneFormEquiv)
open Sobolev (axis)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X} {t : ℝ}

local notation "D" => ClosedData.cylinder 0 s X

def frameDerivative (z : ℝ × X) := frameLength (H.P z.1) (H.frame z.1) z.2
def rotation := H.transport.rotation H.frame

def rotationForm : SlabField 0 1 := fun z =>
  (oneFormEquiv X).symm (((H.γ z).flip (H.frame z.1 z.2 1)).comp
    (fderiv ℝ (fun y => H.frame z.1 y 0) z.2 +
      (Curvature.Chart.christoffel (fun y => H.γ (z.1,y)) z.2).flip
        (H.frame z.1 z.2 0))).toLinearMap

theorem rotation_eval (z : ℝ × X) (v : X) :
    oneFormEquiv X (H.rotationForm z) v = H.rotation z v := by
  rw [rotationForm,LinearEquiv.apply_symm_apply]
  rfl

theorem derivative_zero (y : X) :
    H.frameDerivative (0,y) = frameLength (H.P 0) H.e y := by
  have he : H.frame 0 = H.e := funext H.frame_zero
  unfold frameDerivative
  rw [he]

def framed (ht : t ∈ Icc 0 s) : Sharp.Frame.Leaf Λ ⊤ where
  P := H.P t
  e := H.frame t
  smooth i := contDiffOn_univ.mp ((H.frame_smooth i).comp (f := fun x => (t,x))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht,hx⟩))
  ortho := H.evolution.ortho t ht
  bound := le_top

theorem rotation_omega (ht : t ∈ Icc 0 s) (y v : X) :
    H.rotation (t,y) v = (H.framed ht).omega y v 1 0 := by
  have he : (H.P t).g = fun y => H.γ (t,y) := funext (H.P_g ht)
  change _ = (H.P t).g y (fderiv ℝ (fun x => H.frame t x 0) y v +
    Curvature.Chart.christoffel (H.P t).g y v (H.frame t y 0)) (H.frame t y 1)
  rw [he]
  rfl

theorem one_length_sq (hz : z ∈ D) (ξ : SlabField 0 1) :
    H.length ξ z ^ 2 = ∑ i, oneFormEquiv X (ξ z) (H.frame z.1 z.2 i) ^ 2 := by
  rw [← H.dual_length hz]
  have ho := H.frame_orthogonal hz
  have he := ho.squared (SectionCurl.Commutator.raised H.γ (SectionCurl.Commutator.read ξ) z)
  refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← ho.coord]
  apply congrArg (· ^ (2:ℕ))
  rw [ContinuousLinearMap.toBilinForm_apply,H.transport.γ_symm (H.on_face hz),
    H.transport.commutator_metric.raised_pair hz]
  rfl

theorem derivative_sq (hz : z ∈ D) :
    H.frameDerivative z ^ 2 = 2 * H.length H.rotationForm z ^ 2 := by
  rw [H.one_length_sq hz,Finset.mul_sum]
  let L := H.framed hz.1
  refine (L.square_length z.2).trans (Finset.sum_congr rfl fun i _ => ?_)
  let v := L.e z.2 i
  have hd (j) : L.omega z.2 v j j = 0 := by linarith only [L.omega_skew z.2 v j j]
  rw [H.rotation_eval,H.rotation_omega hz.1]
  change ∑ j, ∑ k, L.omega z.2 v k j ^ 2 = 2 * L.omega z.2 v 1 0 ^ 2
  simp only [Fin.sum_univ_two,hd,L.omega_skew z.2 v 0 1]
  ring

theorem rotation_le (hz : z ∈ D) : H.length H.rotationForm z ≤ H.frameDerivative z := by
  apply le_of_sq_le_sq _ (show 0 ≤ H.frameDerivative z from Real.sqrt_nonneg _)
  rw [H.derivative_sq hz]
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

theorem rotation_axis (hz : z ∈ D) (i : Fin 2) :
    |H.rotation z (axis i)| ≤ H.frameDerivative z * √Λ := by
  have h := (H.comparison z hz (axis i)).2
  rw [Sobolev.norm_axis,one_pow,mul_one] at h
  rw [← H.rotation_eval]
  exact (H.one_le_length hz H.rotationForm _).trans
    (mul_le_mul (H.rotation_le hz) (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem frame_norm (hz : z ∈ D) (i : Fin 2) : ‖H.frame z.1 z.2 i‖ ≤ √Λ := by
  have hh := (H.comparison z hz (H.frame z.1 z.2 i)).1
  rw [H.frame_ortho hz,if_pos rfl,inv_mul_le_iff₀ (zero_lt_one.trans_le H.one_le),mul_one] at hh
  exact Real.le_sqrt_of_sq_le hh

theorem derivative_le (hz : z ∈ D) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, |H.rotation z (axis i)| ≤ b) :
    H.frameDerivative z ≤ 4 * (√Λ * b) := by
  have hi (i : Fin 2) : |H.rotation z (H.frame z.1 z.2 i)| ≤ 2 * (√Λ * b) := by
    let v := H.frame z.1 z.2 i
    rw [← H.rotation_eval,← Sobolev.sum_coord_axis (H.frame z.1 z.2 i),map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have he (j : Fin 2) : |v j| ≤ √Λ :=
      (PiLp.norm_apply_le v j).trans (H.frame_norm hz i)
    refine (Finset.sum_le_sum (g := fun _ => √Λ * b) fun j _ => ?_).trans_eq ?_
    · rw [map_smul,smul_eq_mul,abs_mul,H.rotation_eval]
      exact mul_le_mul (he j) (h j) (abs_nonneg _) (Real.sqrt_nonneg _)
    · simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [H.derivative_sq hz,H.one_length_sq hz]
  simp only [Fin.sum_univ_two,H.rotation_eval]
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) (hi 0) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hi 1) 2
  rw [sq_abs] at h₀ h₁
  linarith only [h₀,h₁]

end Curvature.Optical.BroadFace
