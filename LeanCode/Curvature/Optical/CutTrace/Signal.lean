import Curvature.Optical.CutTrace.Leaf
import Curvature.Optical.CutTrace.Rotation

/-!
# The scalar and one-form curvature traces

The signed Gauss, Ricci and Codazzi identities are used on the same
positive plane frame. The rotation form gives J times the Gaussian
curvature, and the reciprocal density acts by compact-test multiplication.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.Frame (SlabField)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η t B : ℝ} {H : Hodge.Setting s E M} {P : Planar.Geometry K s}

def weightedCost (K : ℝ) := 2 * rotationCost K (positiveCost K)
def gaussCost (K : ℝ) := multiplierCost (K^3) * weightedCost K
def rhoCost (K : ℝ) := gaussCost K + 4*(leafCost K)^2
def sigmaCost (K : ℝ) := 2 * gradientCost K (leafCost K) 1 + 2*(leafCost K)^2
def betaCost (K : ℝ) := 4 * gradientCost K (leafCost K) 2 + 4*(leafCost K)^2

namespace Assumptions

variable (h : Assumptions H P η)
include h

theorem weighted_bound (ht : t ∈ Icc 0 s) :
    Weak (-(1/2)) (fun x => weightedGauss H (t,x)) (weightedCost K * η) := by
  have hh (i j) := (h.rotation_bound (zero_le_one.trans (one_le_positiveCost h.pos))
    h.controls ht i).half_derivative (smooth_slice (rotation_smooth H i) ht) j
  rw [show (fun x => weightedGauss H (t,x)) = _ from funext (weightedGauss_eq H ht),
    weightedCost,two_mul,add_mul]
  exact (hh 0 1).sub (hh 1 0)

theorem gauss_bound (ht : t ∈ Icc 0 s) :
    Weak (-(1/2)) (fun x => gauss H (t,x)) (gaussCost K * η) := by
  have hh := (h.weighted_bound ht).coeff (h.invJ_coeff ht) (.inr rfl)
  have he : (fun x => (H.J (t,x))⁻¹ * weightedGauss H (t,x)) = fun x => gauss H (t,x) := by
    funext x
    rw [weightedGauss,inv_mul_cancel_left₀ (H.J_pos (ClosedData.mem ht)).ne']
  rw [he] at hh
  rw [gaussCost,mul_assoc]
  exact hh

theorem square_bound : (leafCost K * η)^2 ≤ (leafCost K)^2 * η := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [h.eta.1,h.eta.2]) (sq_nonneg _)

variable (r : Rows H)
include r

theorem rho_bound (ht : t ∈ Icc 0 s) :
    Weak (-(1/2)) (fun x => H.ρ (t,x)) (rhoCost K * η) := by
  have hh := (h.gauss_bound ht).neg.add (h.leaf r ht).quadratic_bound.weak
  rw [show (fun x => H.ρ (t,x)) = _ from funext (r.gauss t ht)]
  apply hh.mono
  unfold rhoCost
  linarith only [h.square_bound]

theorem sigma_bound (ht : t ∈ Icc 0 s) :
    Weak (-(1/2)) (fun x => sigma H (t,x)) (sigmaCost K * η) := by
  have L := h.leaf r ht
  have ha := h.gradOne_bound ht L.torsion
  have hh := ((ha 0 1).sub (ha 1 0)).add L.mixed_bound.weak
  rw [show (fun x => sigma H (t,x)) = _ from funext (r.normal t ht)]
  apply hh.mono
  unfold sigmaCost gradientCost
  linarith only [h.square_bound]

theorem beta_bound (ht : t ∈ Icc 0 s) (i : Pair) :
    Weak (-(1/2)) (fun x => first H H.β i (t,x)) (betaCost K * η) := by
  have L := h.leaf r ht
  have ha := h.gradTwo_bound ht L.out
  have hd := Weak.sum₂ (fun j => ha j j i)
  have hg := Weak.sum₂ (fun j => ha i j j)
  have htau := (L.trace_out.product (L.torsion i)).weak
  have hp := Weak.sum₂ (fun j => ((L.out i j).product (L.torsion j)).weak)
  rw [show (fun x => first H H.β i (t,x)) = _ from funext (fun x => r.beta t ht x i)]
  refine (((hd.neg.add hg).add htau).sub hp).mono ?_
  unfold betaCost gradientCost
  linarith only [h.square_bound]

theorem betaBar_bound (ht : t ∈ Icc 0 s) (i : Pair) :
    Weak (-(1/2)) (fun x => betaBar H i (t,x)) (betaCost K * η) := by
  have L := h.leaf r ht
  have ha := h.gradTwo_bound ht L.incoming
  have hd := Weak.sum₂ (fun j => ha j j i)
  have hg := Weak.sum₂ (fun j => ha i j j)
  have htau := (L.trace_in.product (L.torsion i)).weak
  have hp := Weak.sum₂ (fun j => ((L.incoming i j).product (L.torsion j)).weak)
  rw [show (fun x => betaBar H i (t,x)) = _ from funext (fun x => r.betaBar t ht x i)]
  refine (((hd.sub hg).add htau).sub hp).mono ?_
  unfold betaCost gradientCost
  linarith only [h.square_bound]

end Assumptions
end Curvature.Optical.CutTrace
