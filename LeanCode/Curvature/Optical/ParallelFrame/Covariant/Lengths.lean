import Curvature.Optical.ParallelFrame.Covariant.Metric
import Curvature.Optical.ParallelFrame
import Curvature.Optical.ParallelFrame.RaySup

/-!
# Intrinsic lengths of the transported one-forms

For `st:fd096-1:frame-covariant`, the section metric in the
transported chart and the plane metric agree on every time slice.
Use this agreement for the inverse of the flat map, the covector
pairing and the spatial gradient.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X)
open Sharp.Frame (basis SlabField)
open Tensor (oneFormEquiv)
open SectionCurl.Commutator (read raised square covector covector_read timeOne gradOne)
open ClosedData (cylinder)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}
    {ξ : SlabField 0 1}

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "D" => ClosedData.cylinder 0 s X

theorem length_nonneg {r q : ℕ} (F : SlabField r q) (z : ℝ × X) :
    0 ≤ H.length F z := Real.sqrt_nonneg _

theorem frame_orthogonal (hz : z ∈ D) :
    Observer.OrthoFrame (H.γ z).toBilinForm (H.frame z.1 z.2) := H.frame_ortho hz

theorem dual_eq (hz : z ∈ D) (ξ : SlabField 0 1) :
    ((H.P z.1).riemannian.flat z.2).symm (oneFormEquiv X (ξ z)) = raised H.γ (read ξ) z := by
  apply ((H.P z.1).riemannian.flat z.2).injective
  rw [LinearEquiv.apply_symm_apply]
  ext w
  change read ξ z w = (H.P z.1).g z.2 (raised H.γ (read ξ) z) w
  rw [H.P_g hz.1,raised,(H.transport.γ_invertible (H.on_face hz)).self_apply_inverse]

theorem square_one (hz : z ∈ D) (ξ : SlabField 0 1) :
    H.length ξ z ^ 2 = square H.γ (read ξ) z := by
  have hh := Bochner.tensorNorm_sq (p := z.2) (H.P z.1).riemannian (ξ z)
  erw [Tensor.metricPair_oneForm,H.dual_eq hz ξ] at hh
  exact hh

theorem dual_length (hz : z ∈ D) (ξ : SlabField 0 1) :
    H.γ z (raised H.γ (read ξ) z) (raised H.γ (read ξ) z) = H.length ξ z^2 := by
  rw [H.square_one hz ξ]
  exact H.transport.commutator_metric.raised_pair hz _ _

theorem one_le_length (hz : z ∈ D) (ξ : SlabField 0 1) (v : X) :
    |oneFormEquiv X (ξ z) v| ≤ H.length ξ z * √(H.γ z v v) := by
  have hp := H.length_nonneg ξ z
  have hn := (H.frame_orthogonal hz).squared v
  have hv : 0 ≤ H.γ z v v := hn.symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hv,← H.dual_length hz]
  have hc := (H.frame_orthogonal hz).cauchy (raised H.γ (read ξ) z) v
  change H.γ z (raised H.γ (read ξ) z) v ^ 2 ≤ _ at hc
  rw [H.transport.γ_symm (H.on_face hz) _ v,H.transport.commutator_metric.raised_pair hz] at hc
  exact hc

theorem frame_one_le (hz : z ∈ D) (ξ : SlabField 0 1) (i : Fin 2) :
    |oneFormEquiv X (ξ z) (H.frame z.1 z.2 i)| ≤ H.length ξ z := by
  have hh := H.one_le_length hz ξ (H.frame z.1 z.2 i)
  rwa [H.frame_ortho hz,if_pos rfl,Real.sqrt_one,mul_one] at hh

theorem frame_two_le (hz : z ∈ D) (F : SlabField 0 2) (i j : Fin 2) :
    |bilinear (F z) (H.frame z.1 z.2 i) (H.frame z.1 z.2 j)| ≤ H.length F z := by
  apply le_of_sq_le_sq _ (H.length_nonneg _ _)
  rw [sq_abs]
  have he := H.evolution.orthogonal hz.1 z.2
  have hh := ParallelFrame.slot_sq he (F z) (H.frame z.1 z.2 i) (H.frame z.1 z.2 j)
  rw [H.P_g hz.1,H.frame_ortho hz,H.frame_ortho hz,if_pos rfl,if_pos rfl,one_mul,mul_one] at hh
  exact hh

theorem time_one_eq (hξ : Sharp.Frame.Smooth s ξ) (hz : z ∈ D) (v : X) :
    oneFormEquiv X (H.Dt ξ z) v = timeOne J H.γ (read ξ) z v := by
  have hh := SectionCurl.Commutator.Dt_covector (γ := H.γ)
    («J» := J) (z := z) (SectionCurl.Commutator.read_smooth hξ) hz
  rw [covector_read,SectionCurl.Dt,H.transport.A_eq hz] at hh
  exact (congrArg (fun t => oneFormEquiv X t v) hh).trans
    (SectionCurl.Commutator.covector_apply _ _ _)

theorem grad_one_eq (hξ : Sharp.Frame.Smooth s ξ) (hz : z ∈ D) (v w : X) :
    bilinear (H.gradient ξ z) v w = gradOne J H.γ (read ξ) z v w := by
  have hh := SectionCurl.Commutator.spatialGradient_covector («J» := J) (γ := H.γ)
    (z := z) (SectionCurl.Commutator.read_smooth hξ) hz (H.transport.cutMetric hz.1)
  rw [covector_read] at hh
  have he : (H.P z.1).g = fun y => H.γ (z.1,y) := funext (H.P_g hz.1)
  have he' : H.gradient ξ z =
      SectionCurl.spatialGradient (H.transport.cutMetric hz.1) (fun y => ξ (z.1,y)) z.2 := by
    unfold Chart.gradient Sharp.Frame.spatialGradient SectionCurl.spatialGradient
      Tensor.covariantDerivative Tensor.covarAt Tensor.gamma Heat.Plane.Comparable.field
    simp only [he]
  erw [he',hh,SectionCurl.Commutator.tensor_apply]

end Curvature.Optical.BroadFace
