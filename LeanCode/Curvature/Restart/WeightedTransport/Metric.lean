import Curvature.Restart.WeightedTransport.Calculus
import Curvature.Restart.WeightedExterior.Pointwise

/-!
# Smooth spatial coefficients of the normal evolution

All derivatives in the Ricci identity refer to the ambient
coordinate representative on the open exterior. No harmonic
condition is imposed on the spatial coordinates.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

open Transport

namespace Slice
variable (h : Slice R Λ M g k n)
include h

theorem smooth_inverse : ContDiffOn ℝ ∞ (fun x => (g x)⁻¹) (exterior R) := by
  apply (exterior R).isOpen.contDiffOn_iff.mpr
  intro y hy
  have hh := (g y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (h.metric₂.inv y hy))
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ hh.unit).comp y
    (h.g_smooth.contDiffAt ((exterior R).isOpen.mem_nhds hy))

theorem smooth_a (i j : Idx) : ContDiffOn ℝ ∞ (fun y => (g y)⁻¹ i j) (exterior R) :=
  RicciCoordinates.coord_regular h.smooth_inverse i j

theorem smooth_gradient (i j k' : Idx) :
    ContDiffOn ℝ ∞ (fun y => grad g y i j k') (exterior R) :=
  RicciCoordinates.coord_regular (smooth_part h.g_smooth i) j k'

theorem smooth_C (j : Idx) : ContDiffOn ℝ ∞ (C g j) (exterior R) :=
  ContDiffOn.sum (s := Finset.univ) fun a _ => ContDiffOn.sum (s := Finset.univ) fun c _ =>
    (h.smooth_a a c).mul ((h.smooth_gradient a c j).sub
      ((contDiffOn_const (c := (1/2:ℝ))).mul (h.smooth_gradient j a c)))

theorem smooth_V (p j : Idx) : ContDiffOn ℝ ∞ (V g n p j) (exterior R) :=
  contDiffOn_const.mul ((h.n_smooth.mul (smooth_part (h.smooth_C j) p)).sub
    (smooth_part (smooth_part h.n_smooth j) p))

theorem smooth_polynomial {a q : ℕ} {P : Mat → RicciCoordinates.Jet 3 → ℝ}
    (hP : Bidegree a q P) :
    ContDiffOn ℝ ∞ (fun y => P (g y)⁻¹ (grad g y)) (exterior R) := by
  induction hP with
  | matrix i j => exact h.smooth_a i j
  | jet i j l => exact h.smooth_gradient i j l
  | scale c _ ih => exact contDiffOn_const.mul ih
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | sub _ _ h₁ h₂ => exact h₁.sub h₂
  | sum _ ih => exact ContDiffOn.sum fun i _ => ih i
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem smooth_kSquare (i j : Idx) : ContDiffOn ℝ ∞ (kSquare g k i j) (exterior R) :=
  ContDiffOn.sum fun a _ => ContDiffOn.sum fun c _ =>
    ((h.smooth_a a c).mul (RicciCoordinates.coord_regular h.k_smooth i a)).mul
      (RicciCoordinates.coord_regular h.k_smooth j c)

theorem smooth_symbol (l i j : Idx) : ContDiffOn ℝ ∞ (Γ g l i j) (exterior R) :=
  h.smooth_polynomial (RicciCoordinates.G_degree l i j)

theorem smooth_lower (i j : Idx) : ContDiffOn ℝ ∞ (lowerK g k n i j) (exterior R) :=
  (ContDiffOn.sum fun l _ =>
    (h.smooth_symbol l i j).mul (smooth_part h.n_smooth l)).add
      (h.n_smooth.mul ((h.smooth_polynomial (RicciCoordinates.Q_degree i j)).sub
        (contDiffOn_const.mul (h.smooth_kSquare i j))))

theorem smooth_𝒟 (p j : Idx) : ContDiffOn ℝ ∞ (𝒟 g k p j) (exterior R) :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun a _ =>
    (h.smooth_a i a).mul (smooth_part (smooth_K h.k_smooth p a j) i)

theorem smooth_G (p i j : Idx) : ContDiffOn ℝ ∞ (G g k n p i j) (exterior R) := by
  have hn := h.n_smooth
  have hc := h.smooth_C
  exact ((smooth_part (h.smooth_lower i j) p).sub
    (ContDiffOn.sum fun r _ => ContDiffOn.sum fun l _ =>
      (smooth_part (hn.mul (h.smooth_a r l)) p).mul (smooth_H h.g_smooth r l i j))).add
      (contDiffOn_const.mul ((((smooth_part hn p).mul ((smooth_part (hc j) i).add
        (smooth_part (hc i) j))).sub ((smooth_part hn i).mul (smooth_part (hc j) p))).sub
          ((smooth_part hn j).mul (smooth_part (hc i) p))))

theorem smooth_F (p r i j : Idx) : ContDiffOn ℝ ∞ (F k n p r i j) (exterior R) :=
  ((((smooth_part (smooth_part h.n_smooth r) p).neg).mul
    (RicciCoordinates.coord_regular h.k_smooth i j)).sub
      ((smooth_part h.n_smooth p).mul (smooth_K h.k_smooth r i j))).sub
        ((smooth_part h.n_smooth r).mul (smooth_K h.k_smooth p i j))

end Slice
end Curvature.Restart.Exterior
