import Curvature.Initial.CapDerivative.Geometry

/-!
# The angular increment in the transverse phase derivative

The normal at the cap center is annihilated by the fixed skew
field. Expanding the difference of the two normals in Cartesian
axes gives the three coefficients of the leading term.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis classicalGradient)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

theorem scale_du (P : Pair) (x v : Space) (w : Sphere) :
    P.G.a w x * fderiv ℝ (P.G.phase w).u x v = P.G.metric.dot x v (P.G.N w x) := by
  rw [(P.G.phase w).du (mem_univ x),mul_inv_cancel_left₀ (P.G.a_pos w x).ne',
    P.G.metric.symmetric (mem_univ x)]

theorem amplitude_sum (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (A : Mat 3)
    (x : Space) (w : Sphere) :
    amplitude P s b A (x,w) = ∑ j, (tangent P s A x j : ℂ) *
      Differentiate.partialX j (weighted P.G b 1) (x,w) := by
  unfold amplitude
  conv_lhs => rw [← Sobolev.sum_coord_axis (tangent P s A x)]
  simp only [map_sum,map_smul,Complex.real_smul,Differentiate.partialX]

theorem normal_continuous (P : Pair) :
    Continuous (fun z : Space × Sphere => P.G.N z.2 z.1) := by
  let L : Space × Sphere → Space × Space := fun z => (z.1,z.2.val)
  have hc : Continuous L := continuous_fst.prodMk continuous_snd.subtype_val
  have hh := (CapTests.lift_normal P.G).continuousOn.comp_continuous hc
    (fun z => Cap.Outer.mem z.1 z.2)
  exact hh.congr fun z => by simp [L,Cap.Outer.lift]

namespace Data
variable (h : Data P s t b D E K Cco cT A)
local notation "Z₀" => tangent P s A
local notation "hc" => P.caps.scale

include h

theorem leading_continuous (j : Fin 3) : Continuous (leading P s b j) := by
  have h₀ : Continuous (fun z : Space × Sphere => P.G.N s.center z.1) :=
    (normal_continuous P).comp (f := fun z : Space × Sphere => (z.1,s.center))
      (continuous_fst.prodMk continuous_const)
  have hi : Continuous (increment P s j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((continuous_const (y := hc⁻¹)).smul ((normal_continuous P).sub h₀))
  exact h.smooth.continuous.mul (Complex.continuous_ofReal.comp hi)

theorem cancellation (x : Space) :
    P.G.metric.dot x (Z₀ x) (P.G.N s.center x) = 0 := by
  rw [← scale_du,h.annihilates,mul_zero]

theorem phase_increment (x : Space) (w : Sphere) :
    P.G.a w x * fderiv ℝ (P.G.phase w).u x (Z₀ x) =
      hc * ∑ j, coefficient P s A x j * increment P s j (x,w) := by
  let V := hc⁻¹ • (P.G.N w x - P.G.N s.center x)
  have he : P.G.metric.dot x (Z₀ x) V =
      ∑ j, coefficient P s A x j * increment P s j (x,w) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis V]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  rw [scale_du,← he,← smul_eq_mul,← map_smul]
  unfold V
  rw [smul_inv_smul₀ P.caps.scale_pos.ne',map_sub,h.cancellation,sub_zero]

theorem leading_sum (x : Space) (w : Sphere) :
    ∑ j, (Z₀ x j : ℂ) * Differentiate.leading P.G.u (weighted P.G b 1) j (x,w) =
      (hc : ℂ) * ∑ j, (coefficient P s A x j : ℂ) * leading P s b j (x,w) := by
  have he := congrArg Complex.ofReal (h.phase_increment x w)
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sum] at he
  calc
    _ = b.value (x,w) * ((P.G.a w x : ℂ) *
        (fderiv ℝ (P.G.phase w).u x (Z₀ x) : ℂ)) := by
      conv_rhs => rw [← Sobolev.sum_coord_axis (Z₀ x)]
      simp only [map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,
        Finset.mul_sum,Differentiate.leading,Differentiate.partialX,weighted,pow_one]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = _ * (_ * (_ * (fderiv ℝ (fun y => P.G.u (y,w)) x (axis j) : ℂ)))
      ring
    _ = _ := by
      rw [he,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Complex.ofReal_mul]; unfold leading; ring

end Data
end Curvature.Initial.CapFactor
