import Curvature.Initial.Incoming.Basic
import Curvature.Initial.FirstOrder
import Curvature.Initial.ForcedStrip.VectorTrace.Path
import Curvature.Sharp.PlaneAction

/-!
# Scalar Fourier norms of the incoming traces

Taking one complex Cartesian component after complexification
is a contraction. This also applies to the single real scalar
in the real-valued trace theorem.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open FourierTransform
open Sobolev (Hs Complexified)
open Sharp (complexBasis coordinateH coordinateLp)
open ForcedStrip.Norms (represents_of_ae)

set_option maxHeartbeats 1300000 in
theorem half_component {E ι : Type} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OrthonormalBasis ι ℝ E) (i : ι) {u : Hs.realSpace (1/2) 2 E} {F : Plane → E}
    (hu : ⇑(Hs.realPhysical (by norm_num) u) =ᵐ[volume] F) :
    size (1/2) (fun y => (e.repr (F y) i : ℂ)) ≤ ‖u‖ₑ := by
  let L := complexBasis e
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have he : Hs.physical hp (coordinateH L i (1/2) u.val) =
      coordinateLp L i (Hs.physical hp u.val) := by
    apply (Lp.fourierTransformₗᵢ Plane ℂ).injective
    change 𝓕 (Hs.physical hp (coordinateH L i (1/2) u.val)) =
      𝓕 (coordinateLp L i (Hs.physical hp u.val))
    rw [Sharp.coordinate_fourier]
    refine Lp.ext (((Hs.fourier_physical hp _).trans (Sharp.coordinateH_frequency L i u.val)).trans
      (EventuallyEq.trans ?_ (Sharp.coordinateLp_apply L i _).symm))
    filter_upwards [Hs.fourier_physical hp u.val] with ξ hξ
    rw [hξ]
  have ha : ⇑(Hs.physical hp (coordinateH L i (1/2) u.val)) =ᵐ[volume]
      (fun y => (e.repr (F y) i : ℂ)) := by
    rw [he]
    filter_upwards [Sharp.coordinateLp_apply L i (Hs.physical hp u.val),
      Hs.realPhysical_embed hp u,hu] with y hy h₁ h₂
    rw [hy,← h₁,h₂]
    exact Sharp.complexBasis_repr e _ _
  rw [(represents_of_ae hp ha).size_eq]
  exact enorm_le_iff_norm_le.mpr (Sharp.coordinateH_norm L i u.val)

theorem half_scalar {u : Hs.realSpace (1/2) 2 ℝ} {F : Plane → ℝ}
    (hu : ⇑(Hs.realPhysical (by norm_num) u) =ᵐ[volume] F) :
    size (1/2) (fun y => (F y : ℂ)) ≤ ‖u‖ₑ := by
  simpa only [OrthonormalBasis.singleton_repr] using!
    half_component (OrthonormalBasis.singleton (Fin 1) ℝ) 0 hu

theorem half_trace {ι : Type} [Fintype ι] {b : ℝ} {f : Label → ℝ}
    {T : ι → Ambient → ℝ} {z : ι → FirstOrder.Trace b}
    (hz : FirstOrder.Represents b f T z) (i : ι) (s : ℝ) (hs : s ∈ times b) :
    size (1/2) (fun y => (T i (Φ f (s,y)) : ℂ)) ≤ FirstOrder.traceSize z :=
  (half_scalar (hz i ⟨s,hs⟩)).trans
    ((Finset.single_le_sum (f := fun j => ‖z j ⟨s,hs⟩‖ₑ) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (le_iSup (fun t : times b => ∑ j, ‖z j t‖ₑ) ⟨s,hs⟩))

variable {C ε b : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : NormalizedPrefix C ε g₀ k₀ Q u b)
include H

theorem metric_half (s : ℝ) (hs : s ∈ times b) (i j k : Fin 3) :
    size (1/2) (fun y => (grad (rotate Q g₀) (Φ u.solution.f (s,y)) i j k : ℂ)) ≤
      ENNReal.ofReal (FirstOrder.Metric.traceCost C * ε) := by
  obtain ⟨z,hz,hb⟩ := FirstOrder.Metric.trace_path H.measures H.prepared.constant
    H.prepared.positive_size.le H.derivative_bound
  let t : times b := ⟨s,hs⟩
  have he := half_component (EuclideanSpace.basisFun (Fin 3 × Fin 3 × Fin 3) ℝ) (i,j,k) (hz t)
  exact he.trans ((enorm_le_iff_norm_le.mpr (z.norm_coe_le_norm t)).trans hb)

end Curvature.Initial.Incoming
