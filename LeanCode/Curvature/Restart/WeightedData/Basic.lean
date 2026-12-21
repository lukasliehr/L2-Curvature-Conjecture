import Curvature.Restart.WeightedTransport.Basic

/-!
# Energy of the weighted exterior arrays

For Lemma 133.15 (`st:fd204-2:weighted-data`), only the tensor
slots are contracted with the inverse metric. The first, labelling,
derivative index is summed with the Euclidean metric.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def ζ (m : X → ℝ) (x : X) := m x / weight x

def Usq (g k : X → Mat) (x : X) : ℝ :=
  (weight x)⁻¹ ^ 2 * ‖g x - I‖ ^ 2 + ‖D 1 g x‖ ^ 2 + ‖k x‖ ^ 2

def Wsq (g k : X → Mat) (x : X) : ℝ :=
  weight x ^ 2 * (‖Karray k x‖ ^ 2 + ‖Harray g x‖ ^ 2) + Usq g k x

def pairK (a : Mat) (P Q : Array3) : ℝ :=
  ∑ p, ∑ i, ∑ j, ∑ l, ∑ d, a i l * a j d * P (p,i,j) * Q (p,l,d)

def pairH (a : Mat) (P Q : Array4) : ℝ :=
  ∑ p, ∑ i, ∑ j, ∑ l, ∑ d, ∑ r, ∑ t,
    a i l * a j d * a r t * P (p,r,i,j) * Q (p,t,l,d)

def density (g k : X → Mat) (m : X → ℝ) (x : X) : ℝ :=
  m x ^ 2 * (pairK (g x)⁻¹ (Karray k x) (Karray k x) +
    pairH (g x)⁻¹ (Harray g x) (Harray g x)) + ζ m x ^ 2 * Usq g k x

def energy (R : ℝ) (g k : X → Mat) (m : X → ℝ) : ℝ :=
  ∫ x, density g k m x ∂vol (exterior R)

def sizeSq (R : ℝ) (g k : X → Mat) (m : X → ℝ) : ℝ :=
  ∫ x, ζ m x ^ 2 * Wsq g k x ∂vol (exterior R)

theorem Usq_nonneg (g k : X → Mat) (x : X) : 0 ≤ Usq g k x := by unfold Usq; positivity

theorem Wsq_nonneg (g k : X → Mat) (x : X) : 0 ≤ Wsq g k x := by
  unfold Wsq
  have := Usq_nonneg g k x
  positivity

theorem weighted_split (g k : X → Mat) (m : X → ℝ) (x : X) :
    ζ m x ^ 2 * Wsq g k x =
      m x ^ 2 * (‖Karray k x‖ ^ 2 + ‖Harray g x‖ ^ 2) + ζ m x ^ 2 * Usq g k x := by
  rw [Wsq,mul_add,← mul_assoc,← mul_pow,ζ,div_mul_cancel₀ _ (Weighted.weight_pos x).ne']

end Curvature.Restart.Exterior
