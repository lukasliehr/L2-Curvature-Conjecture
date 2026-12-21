import Curvature.Restart.WeightedTransport.Metric
import Curvature.Restart.WeightedTransport.MetricEvolution

/-!
# Differentiating the second normal equation

Use the Ricci identity in arbitrary coordinates. The two derivatives
of V account for all third derivatives of the lapse and the gauge.
Only first derivatives of coefficients remain in the error G.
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

def principal (g : X → Mat) (n : X → ℝ) (i j : Idx) (x : X) :=
  ∑ r, ∑ l, n x * (g x)⁻¹ r l * H g r l i j x

def expanded (g k : X → Mat) (n : X → ℝ) (i j : Idx) (x : X) :=
  -part i (part j n) x - principal g n i j x +
    (1/2:ℝ) * n x * (part i (C g j) x + part j (C g i) x) + lowerK g k n i j x

variable (h : Slice R Λ M g k n) (hx : x ∈ exterior R)
include h hx

theorem expanded_eq (i j : Idx) :
    -nHess g n i j x + n x * (ricci g x i j - 2 * kSquare g k i j x) =
      expanded g k n i j x := by
  have he : principal g n i j x =
      n x * (1/2:ℝ) * ∑ r, ∑ l, (g x)⁻¹ r l * hess g x r l i j := by
    simp only [principal,Finset.mul_sum,H_apply h.g_smooth hx]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h.metric₂.ricci_formula hx,expanded,he,lowerK,nHess,C,C]
  ring

theorem derivative_principal (p i j : Idx) :
    Diff p x (principal g n i j)
      ((∑ r, ∑ l, part p (fun y => n y * (g y)⁻¹ r l) x * H g r l i j x) +
        n x * (∑ r, ∑ l, (g x)⁻¹ r l * part r (H g p l i j) x)) := by
  have hd := Diff.sum fun r => Diff.sum fun l =>
    (Diff.of_smooth (h.n_smooth.mul (h.smooth_a r l)) hx p).mul
      (Diff.of_smooth (smooth_H h.g_smooth r l i j) hx p)
  refine ⟨hd.1,hd.2.trans ?_⟩
  simp only [H_deriv h.g_smooth hx p,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem derivative_V (p i j : Idx) :
    part i (V g n p j) x = (1/2:ℝ) *
      (part i n x * part p (C g j) x + n x * part p (part i (C g j)) x -
        part p (part i (part j n)) x) := by
  have hd := (((Diff.of_smooth h.n_smooth hx i).mul
    (Diff.of_smooth (smooth_part (h.smooth_C j) p) hx i)).sub
      (Diff.of_smooth (smooth_part (smooth_part h.n_smooth j) p) hx i)).scale (1/2)
  rw [← exchange (h.smooth_C j) hx i p,← exchange (smooth_part h.n_smooth j) hx i p]
  exact hd.2

theorem derivative_expanded (p i j : Idx) :
    part p (expanded g k n i j) x =
      -n x * (∑ r, ∑ l, (g x)⁻¹ r l * part r (H g p l i j) x) +
        part i (V g n p j) x + part j (V g n p i) x + G g k n p i j x := by
  have hn := Diff.of_smooth (smooth_part (smooth_part h.n_smooth j) i) hx p
  have hc := (Diff.of_smooth (smooth_part (h.smooth_C j) i) hx p).add
    (Diff.of_smooth (smooth_part (h.smooth_C i) j) hx p)
  have he := ((hn.neg.sub (derivative_principal h hx p i j)).add
    (((Diff.of_smooth h.n_smooth hx p).scale (1/2)).mul hc)).add
      (Diff.of_smooth (h.smooth_lower i j) hx p)
  have hl : Diff p x (expanded g k n i j) _ := he
  rw [hl.2,derivative_V h hx,derivative_V h hx,G,
    part_congr hx (fun y hy => exchange h.n_smooth hy j i) p]
  ring

end Transport

open Transport
namespace Evolution
variable {R Λ M b t : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {x : X}
    (h : Evolution R Λ M b g k n) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R)

include h ht hx

theorem expanded_dt (i j : Idx) :
    derivWithin (fun s => k s x i j) (Ici 0) t =
      expanded (g t) (k t) (n t) i j x :=
  (h.dtk t ht x hx i j).trans (expanded_eq (h.slice t ht) hx i j)

theorem dtK (p i j : Idx) :
    derivWithin (fun s => K (k s) p i j x) (Ici 0) t =
      -n t x * (∑ r, ∑ l, (g t x)⁻¹ r l * part r (H (g t) p l i j) x) +
        part i (V (g t) (n t) p j) x + part j (V (g t) (n t) p i) x +
        G (g t) (k t) (n t) p i j x := by
  refine ((h.k_smooth.coord i j).comm ht hx p).trans ?_
  exact (part_congr hx (f := fun y => derivWithin (fun s => k s y i j) (Ici 0) t)
    (h := expanded (g t) (k t) (n t) i j) (fun y hy => h.expanded_dt ht hy i j) p).trans
    (derivative_expanded (h.slice t ht) hx p i j)

theorem has_dtK (p i j : Idx) :
    HasDerivWithinAt (fun s => K (k s) p i j x)
      (-n t x * (∑ r, ∑ l, (g t x)⁻¹ r l * part r (H (g t) p l i j) x) +
        part i (V (g t) (n t) p j) x + part j (V (g t) (n t) p i) x +
        G (g t) (k t) (n t) p i j x) (Ici 0) t := by
  rw [← h.dtK ht hx]
  exact (h.k_smooth.K p i j).has_time ht hx

end Evolution
end Curvature.Restart.Exterior
