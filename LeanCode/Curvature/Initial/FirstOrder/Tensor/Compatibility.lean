import Curvature.Initial.FirstOrder.Tensor.Smooth
import Curvature.Initial.FirstOrder.Tensor.Metric
import Curvature.Initial.FirstOrder.Tensor.Direction

/-!
# Compatibility of the squared length

For Lemma 53.14 use the two covariant terms in the derivative
of the pairing before applying Cauchy-Schwarz. This works at
zeros of a tensor and for any finite list of real copies.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FirstOrder.Tensor
open Parabolic.Graph (Field Label Plane Ambient)
open RicciCoordinates (Mat form field)
open Continuity (region box invRoot invRoot_sq invRoot_pos frame)
open Curvature.Tensor (Entries MatrixJet)
open Sobolev (axis)

variable {m r s : ℕ} {b : ℝ} {g : Field} {f dt : Label → ℝ} {T : TField m r s}
    (h : GraphMeasures.Data b g f dt)
    (hT : ∀ i, ContDiffOn ℝ 1 (entry T i) (region b f))
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

include hT in
private theorem ordinary_jet {x : Ambient} (hx : x ∈ interior (region b f))
    (v : Ambient) (i : Fin m) :
    MatrixJet (fun t => T i (line x v t)) (T i x) (ordinary b f T x v i) := by
  refine ⟨by simp [line],?_⟩
  intro I J
  have hn := mem_interior_iff_mem_nhds.mp hx
  have hh := ((hT (i,I,J)).contDiffAt hn).differentiableAt one_ne_zero
  rw [ordinary,Matrix.of_apply,fderivWithin_of_mem_nhds hn]
  exact hh.hasFDerivAt.hasLineDerivAt v

include h hT

theorem square_derivative {x : Ambient} (hx : x ∈ interior (region b f))
    (v : Ambient) : fderiv ℝ (fun y => size g T y ^ 2) x v =
      (∑ i, pair (g x) (cov b g f T x v i) (T i x)) +
      ∑ i, pair (g x) (T i x) (cov b g f T x v i) := by
  have hh := ((square_smooth h hT).contDiffAt (mem_interior_iff_mem_nhds.mp hx)).differentiableAt
    one_ne_zero
  apply (hh.hasFDerivAt.hasLineDerivAt v).unique
  have hd (i : Fin m) (_ : i ∈ Finset.univ) :=
    pair_deriv (ordinary_jet hT hx v i) (metric_jet h x v) (inverse_jet h x v)
  have he (y : Ambient) : size g T y ^ 2 = ∑ i, pair (g y) (T i y) (T i y) :=
    (pair_square (h.definite y) (values T y)).symm
  rw [← Finset.sum_add_distrib]
  change HasDerivAt (fun t : ℝ => size g T (line x v t) ^ 2) _ 0
  simp_rw [he]
  exact HasDerivAt.fun_sum hd

theorem compatible {x : Ambient} (hx : x ∈ interior (region b f)) :
    ‖fderiv ℝ (fun y => size g T y ^ 2) x‖ ≤ 4 * size g T x * derivSize b g f T x := by
  have hx₀ : 0 ≤ size g T x := length_nonneg ..
  have hx₁ : 0 ≤ derivSize b g f T x := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Real.norm_eq_abs,square_derivative h hT hx]
  have h₁ := pair_bound (h.definite x) (cov b g f T x v) (values T x)
  have h₂ := pair_bound (h.definite x) (values T x) (cov b g f T x v)
  have hh := mul_le_mul_of_nonneg_right (directional h T x v) hx₀
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  unfold size at *
  linarith only [hh]

theorem continuous_size : ContinuousOn (size g T) (region b f) := by
  refine (square_smooth h hT).continuousOn.sqrt.congr fun x _ => ?_
  exact (Real.sqrt_sq (show 0 ≤ size g T x from length_nonneg ..)).symm

end Curvature.Initial.FirstOrder.Tensor
