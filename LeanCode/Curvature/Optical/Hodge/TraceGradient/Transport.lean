import Curvature.Optical.Hodge.TraceGradient.Riccati
import Curvature.Optical.Hodge.TraceGradient.Norm

/-!
# Scalar differentiation and the time connection

For `st:hodge:trace-gradient`, the commutation is on the derivatives of
a scalar, including the inward time derivatives. The connection is
accounted for separately in the old covector slot.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (basis SlabField)
open SectionCurl.Commutator (D T D_time D_space D_smooth D_congr mixed slice_smooth)
open Tensor (oneFormEquiv metricPair)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X}

local notation "C" => ClosedData.cylinder 0 s X
local notation "J₀" => Time.Domain.closedInterval G.d.lt

theorem scalar_mixed (hz : z ∈ C) (v : X) :
    derivWithin (fun t => oneFormEquiv X (G.w (t,z.2)) v) (Icc 0 s) z.1 =
      oneFormEquiv X (dP (D J₀ T G.τ) z) v := by
  let V := SectionCurl.Commutator.Z v
  have he : EqOn (fun t => oneFormEquiv X (G.w (t,z.2)) v)
      (fun t => D J₀ V G.τ (t,z.2)) (Icc 0 s) := by
    intro t ht
    dsimp only
    rw [w,dP_eval]
    exact (D_space (J := J₀) G.τ_smooth (z := (t,z.2)) (ClosedData.mem ht) v).symm
  have hh := D_time (D_smooth (J := J₀) V G.τ_smooth) hz
  have hd : HasDerivWithinAt (fun t => oneFormEquiv X (G.w (t,z.2)) v)
      (D J₀ T (D J₀ V G.τ) z) (Icc 0 s) z.1 := hh.congr_of_mem he hz.1
  rw [hd.derivWithin (uniqueDiffOn_Icc G.d.lt z.1 hz.1),mixed G.τ_smooth hz,dP_eval]
  exact D_space (D_smooth (J := J₀) T G.τ_smooth) hz v

theorem Dt_w (hz : z ∈ C) (v : X) :
    oneFormEquiv X (G.Dt G.w z) v =
      oneFormEquiv X (dP (D J₀ T G.τ) z) v - oneFormEquiv X (G.w z) (G.A z v) := by
  have he : oneFormEquiv X (G.Dt G.w z) =
      oneFormEquiv X (dP (D J₀ T G.τ) z) - (oneFormEquiv X (G.w z)).comp (G.A z).toLinearMap := by
    apply basis.ext
    intro i
    rw [Dt,G.P.Dt_dual,G.scalar_mixed hz,LinearMap.sub_apply,LinearMap.comp_apply]
    rfl
  rw [he]
  rfl

theorem derivative_trace_time (hz : z ∈ C) (v : X) :
    oneFormEquiv X (dP (D J₀ T G.τ) z) v =
      -G.n z * (G.τ z + G.defect z) * oneFormEquiv X (G.w z) v -
      2 * metricPair (G.flat z) 0 2 (G.h z) (G.spatial G.weighted hz.1 z.2 v) -
      G.τ z * oneFormEquiv X (dP (G.n * G.defect) z) v +
      (G.length G.h z ^ 2 - G.τ z ^ 2 / 2) * oneFormEquiv X (dP G.n z) v := by
  let t := z.1
  let y := z.2
  let n := SectionCurl.Commutator.slice G.n t
  let d := SectionCurl.Commutator.slice G.defect t
  let τ := SectionCurl.Commutator.slice G.τ t
  let q := SectionCurl.Commutator.slice (G.pair G.h G.h) t
  have hn : DifferentiableAt ℝ n y :=
    (slice_smooth (J := J₀) G.n_smooth hz.1).differentiable (by simp) y
  have hd : DifferentiableAt ℝ d y :=
    (slice_smooth (J := J₀) G.defect_smooth hz.1).differentiable (by simp) y
  have hτ : DifferentiableAt ℝ τ y :=
    (slice_smooth (J := J₀) G.τ_smooth hz.1).differentiable (by simp) y
  have hq : DifferentiableAt ℝ q y := (G.h_pair_smooth hz.1).differentiable (by simp) y
  have he : SectionCurl.Commutator.slice (D J₀ T G.τ) t =
      fun x => -n x * (1/2 * (τ x * τ x) + q x + d x * τ x) := by
    funext x
    exact (G.raychaudhuri (z := (t,x)) (ClosedData.mem hz.1)).trans
      (by simp only [n,d,τ,q,SectionCurl.Commutator.slice,t,sq])
  have ht := ((differentiableAt_const (1/2 : ℝ)).mul (hτ.mul hτ)).add hq
  rw [G.weighted_pair hz,G.h_sq hz,w,dP_eval,dP_eval,dP_eval,dP_eval]
  change fderiv ℝ (SectionCurl.Commutator.slice (D J₀ T G.τ) t) y v =
    -n y * (τ y + d y) * fderiv ℝ τ y v -
      (n y * fderiv ℝ q y v + 2 * fderiv ℝ n y v * q y) -
      τ y * fderiv ℝ (n * d) y v + (q y - τ y ^ 2 / 2) * fderiv ℝ n y v
  erw [he,fderiv_fun_mul hn.neg (ht.add (hd.mul hτ)),fderiv_neg,
    fderiv_add ht (hd.mul hτ),fderiv_mul hd hτ,
    fderiv_add ((differentiableAt_const (1/2 : ℝ)).mul (hτ.mul hτ)) hq,
    fderiv_mul (differentiableAt_const (1/2 : ℝ)) (hτ.mul hτ),
    fderiv_fun_mul hτ hτ,fderiv_fun_mul hn hd]
  simp only [fderiv_const_apply,zero_apply,add_apply,smul_apply,neg_apply,smul_eq_mul,
    Pi.mul_apply,Pi.add_apply,Pi.neg_apply]
  ring

end Curvature.Optical.Hodge.Geometry
