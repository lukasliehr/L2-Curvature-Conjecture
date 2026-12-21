import Curvature.Restart.WeightedTransport.Metric

/-!
# Differentiating the divergence constraint

Only the ordinary divergence of the derivatives of k appears
in the highest order energy. Replace it by the derivative of
the connection terms and the derivative of the inverse metric.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Transport
variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}


def connections (g k : X → Mat) (j : Idx) (x : X) :=
  ∑ i, ∑ a, (g x)⁻¹ i a *
    ∑ l, (Γ g l i a x * k x l j + Γ g l i j x * k x a l)

def divergence (g k : X → Mat) (j : Idx) (x : X) :=
  ∑ i, ∑ a, (g x)⁻¹ i a * K k i a j x

theorem derivative_divergence (h : Slice R Λ M g k n) (hx : x ∈ exterior R) (p j : Idx) :
    part p (divergence g k j) x =
      (∑ i, ∑ a, part p (fun y => (g y)⁻¹ i a) x * K k i a j x) + 𝒟 g k p j x := by
  have he := Diff.sum fun i => Diff.sum fun a =>
    (Diff.of_smooth (h.smooth_a i a) hx p).mul (Diff.of_smooth (smooth_K h.k_smooth i a j) hx p)
  refine he.2.trans ?_
  simp only [Finset.sum_add_distrib,𝒟]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  exact congrArg ((g x)⁻¹ i a * ·) (exchange (RicciCoordinates.coord_regular h.k_smooth a j) hx p i)

end Transport

open Transport
namespace Evolution
variable {R Λ M b t : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {x : X}
    (h : Evolution R Λ M b g k n) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R)

include h ht

theorem connection_divergence (j : Idx) :
    EqOn (divergence (g t) (k t) j) (connections (g t) (k t) j) (exterior R) := by
  intro y hy
  have hm := h.momentum t ht y hy j
  simp only [mul_sub,Finset.sum_sub_distrib] at hm
  exact sub_eq_zero.mp hm

include hx in
theorem divergence_K (p j : Idx) :
    𝒟 (g t) (k t) p j x =
      part p (connections (g t) (k t) j) x -
        ∑ i, ∑ a, part p (fun y => (g t y)⁻¹ i a) x * K (k t) i a j x := by
  rw [← part_congr hx (h.connection_divergence ht j) p,
    derivative_divergence (h.slice t ht) hx,add_sub_cancel_left]

end Evolution
end Curvature.Restart.Exterior
