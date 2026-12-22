import Curvature.Optical.Massive.Correction.Resolution
import Curvature.Optical.Massive.Correction.Joint

/-!
# The corrected time identity in the joint pivot

For `st:a16-massive:correction` the two Bochner derivatives and the
mixed product have different source spaces. Identify their spatial
slices on a common full measure set and apply the ordinary inverse.
The estimate is valid even when the Fourier sum of the time derivative
itself is infinite.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction

open Sharp (X time slab Cutoff)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)
open Besov (Bulk mem_admissible)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open FaceTraces (G H V grad B)
open Graph (Models)
open Sobolev.VectorDistribution (complexInjection_injective)

variable {s C₀ h η C K L : ℝ} {W Y : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {D : Block W} {P : Small C₀ h η} (hd : D.Clifford)

open EnergyProduct (restrict)

variable {χ : Cutoff} {F : Family C₀ h η s} {J : W →ₗᵢ[ℝ] Y}
    {M : ∀ t, Models D (F.slice t) C} {R : Bulk s W →L[ℂ] Bulk s (G W)}

include hd in
theorem finish (hR : Besov.Conclusion χ F M L J R)
    (N : ∀ t, Models D (F.slice t) K)
    {p : Time s → H W} {u : Time s → H (G W)} {v : ℝ × X → G W} (ξ : Time s → V W)
    (hp : MemLp p 2 (intervalMeasure s)) (hu : MemLp u 2 (intervalMeasure s))
    (hv : MemLp v 2 (slab s))
    (h₁ : ∀ᵐ t ∂intervalMeasure s,
      ⇑(u t - grad (N t) (ξ t) : H (G W)) =ᵐ[volume] fun x => v (t,x))
    (h₂ : ∀ᵐ t ∂intervalMeasure s, D.A.compLpL 2 volume (u t) +
      Complex.I • Hs.physical zero_le_one (ξ t) = p t) :
    ∃ (P : Bulk s W) (U E : Bulk s (G W)),
      slice volume P =ᵐ[intervalMeasure s] p ∧ slice volume U =ᵐ[intervalMeasure s] u ∧
      R P = U + E ∧
      Xq χ .two E ≤ (ENNReal.ofReal L * 2 + 1) * Xq χ .two (restrict s v) := by
  obtain ⟨P,hP,_⟩ := path_bulk hp
  obtain ⟨U,hU,_⟩ := path_bulk hu
  obtain ⟨V,hV,he,_⟩ := field_bulk χ hv
  refine ⟨P,U,error D R V,hP,hU,resolve hd hR N P U V ξ ?_ ?_,
    (error_estimate hd hR V).trans_eq (by rw [he])⟩
  · filter_upwards [h₁,hU,hV] with t ht ht' ht''
    rw [ht',add_comm]
    exact (sub_eq_iff_eq_add.mp (Lp.ext (ht.trans ht''.symm)))
  filter_upwards [h₂,hU,hP] with t ht ht' ht''
  rw [ht',ht'',ht]

theorem final_bound {L B m η : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ B) (hm : 0 ≤ m)
    (hη : η ≤ 1) {u e v : ℝ≥0∞}
    (hu : u ≤ ENNReal.ofReal (B*m)) (hv : v ≤ ENNReal.ofReal (B*η*m))
    (he : e ≤ (ENNReal.ofReal L * 2 + 1) * v) :
    u+e ≤ ENNReal.ofReal ((B + (L*2+1)*B)*m) := by
  have hh : B*η*m ≤ B*m := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb hη) hm
  refine (add_le_add hu (he.trans (mul_le_mul_right
    (hv.trans (ENNReal.ofReal_le_ofReal hh)) _))).trans_eq ?_
  rw [add_mul B,ENNReal.ofReal_add (by positivity) (by positivity),mul_assoc (L*2+1),
    ENNReal.ofReal_mul (by positivity : 0 ≤ L*2+1),ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_mul hL,ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

end Curvature.Optical.Massive.Correction
