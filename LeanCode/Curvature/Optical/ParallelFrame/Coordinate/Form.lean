import Curvature.Optical.ParallelFrame.Coordinate.Basic

/-!
# Differentiating the weighted null form

For `st:fd096-1:frame-coordinate` the variation formula involves
the spatial derivative of K. Its lapse factor uses the actual
section differential of n. The signs in the two covariant slots
come from the same spatial connection as the input norm.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X)
open SectionCurl.Commutator (read raised tensor covector gradOne gradVector strip
  D_time D_space D_smooth D_apply D_eval₂ D_congr D_bilinear Z T Γ nablaK correct
  spatial_tensor)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "D" => ClosedData.cylinder 0 s X
local notation "∂₀" => SectionCurl.Commutator.D

theorem second_smooth : ContDiffOn ℝ ∞ H.transport.second D :=
  fun _ hz => (H.transport.smooth_second (H.on_face hz)).regular hz

theorem χ_gradient (hz : z ∈ D) (a b c : X) :
    value (H.gradient H.χ z) ![a,b,c] =
      ∂₀ J (Z a) H.transport.second z b c -
        (H.transport.second z (Γ H.γ z a b) c + H.transport.second z b (Γ H.γ z a c)) := by
  have he : (H.P z.1).g = fun y => H.γ (z.1,y) := funext (H.P_g hz.1)
  have he' : H.gradient H.χ z =
      SectionCurl.spatialGradient (H.transport.cutMetric hz.1)
        (SectionCurl.Commutator.slice (tensor H.transport.second) z.1) z.2 := by
    unfold Chart.gradient Sharp.Frame.spatialGradient SectionCurl.spatialGradient
      Tensor.covariantDerivative Tensor.covarAt Tensor.gamma Heat.Plane.Comparable.field
    simp only [he]
    rfl
  have hv : value (H.gradient H.χ z) ![a,b,c] =
      bilinear (Tensor.insert 0 a (H.gradient H.χ z)) b c := by
    rw [bilinear_apply,value_insert]
    exact congrArg (value _) (by funext i; fin_cases i <;> rfl)
  erw [hv,he',SectionCurl.spatial_insert,spatial_tensor («J» := J) (γ := H.γ)
    H.second_smooth hz (H.transport.cutMetric hz.1),bilinear_ofBilinear]
  rfl

theorem n_partial (hz : z ∈ D) (a : X) :
    ∂₀ J (Z a) H.n z = oneFormEquiv X (Chart.dP H.n z) a := by
  rw [Chart.dP_apply]
  exact D_space («J» := J) H.n_smooth hz a

theorem n_partial_smooth : ContDiffOn ℝ ∞ (read (Chart.dP H.n)) D := by
  have h := SectionCurl.Commutator.smooth_spatial («J» := J) H.n_smooth
  refine h.congr fun z _ => ContinuousLinearMap.ext fun v => ?_
  exact Chart.dP_apply H.n z v

theorem dP_continuous : ContinuousOn (H.length (Chart.dP H.n)) D := by
  have he := H.transport.commutator_metric.square_smooth H.n_partial_smooth
  refine he.continuousOn.sqrt.congr fun z hz => ?_
  exact (Real.sqrt_sq (H.length_nonneg _ _)).symm.trans (congrArg Real.sqrt (H.square_one hz _))

theorem K_spatial (hz : z ∈ D) (a b c : X) :
    nablaK J H.γ z a b c =
      H.n z * value (H.gradient H.χ z) ![a,b,c] +
        oneFormEquiv X (Chart.dP H.n z) a * bilinear (H.χ z) b c := by
  have he : EqOn (SectionCurl.Commutator.K J H.γ)
      (fun q => H.n q • H.transport.second q) (strip J) :=
    fun _ hq => H.transport.K_eq hq
  have hh := D_congr («J» := J) (Z a) (z := z) hz he
  have hd : ∂₀ J (Z a) (SectionCurl.Commutator.K J H.γ) z =
      H.n z • ∂₀ J (Z a) H.transport.second z +
      ∂₀ J (Z a) H.n z • H.transport.second z := by
    rw [hh]
    unfold SectionCurl.Commutator.D
    rw [fderivWithin_fun_smul (SectionCurl.Commutator.unique J _ hz)
      (H.n_smooth.differentiableOn (by simp) _ hz)
      (H.second_smooth.differentiableOn (by simp) _ hz)]
    rfl
  rw [nablaK,hd,H.transport.K_eq hz,H.χ_gradient hz,H.n_partial hz,H.transport.χ_apply]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

end Curvature.Optical.BroadFace
