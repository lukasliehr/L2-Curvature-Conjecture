import Curvature.Restart.WeightedData.Integrable
import Curvature.Restart.WeightedTransport

/-!
# Differentiating the two metric contractions

The inverse metric differentiates in each contracted slot.
The two terms from the array arguments are retained separately
until the symmetry of the inverse metric is used.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def metricRate (g k : X → Mat) (n : X → ℝ) (x : X) : Mat :=
  Matrix.of fun i j => 2 * n x * ((g x)⁻¹ * k x * (g x)⁻¹) i j

def coefficientK (a d : Mat) (P : Array3) :=
  ∑ p, ∑ i, ∑ j, ∑ l, ∑ z, (d i l * a j z + a i l * d j z) * P (p,i,j) * P (p,l,z)

def coefficientH (a d : Mat) (P : Array4) :=
  ∑ p, ∑ i, ∑ j, ∑ l, ∑ z, ∑ r, ∑ t,
    ((d i l * a j z + a i l * d j z) * a r t + a i l * a j z * d r t) *
      P (p,r,i,j) * P (p,t,l,z)

def velocityK (g k : X → Mat) (n : X → ℝ) (x : X) : Array3 :=
  WithLp.toLp 2 fun z =>
    -n x * (∑ r, ∑ l, (g x)⁻¹ r l * part r (H g z.1 l z.2.1 z.2.2) x) +
      part z.2.1 (V g n z.1 z.2.2) x + part z.2.2 (V g n z.1 z.2.1) x + G g k n z.1 z.2.1 z.2.2 x

def velocityH (k : X → Mat) (n : X → ℝ) (x : X) : Array4 :=
  WithLp.toLp 2 fun z => -n x * part z.2.1 (K k z.1 z.2.2.1 z.2.2.2) x +
    F k n z.1 z.2.1 z.2.2.1 z.2.2.2 x

theorem swap_pairs (f : Idx → Idx → Idx → Idx → ℝ) :
    (∑ i, ∑ j, ∑ l, ∑ z, f i j l z) = ∑ i, ∑ j, ∑ l, ∑ z, f l z i j := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun q r : Idx × Idx => f q.1 q.2 r.1 r.2))

theorem pairK_symm {a : Mat} (ha : a.IsSymm) (P Q : Array3) :
    pairK a P Q = pairK a Q P := by
  unfold pairK
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [swap_pairs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => ?_
  rw [ha.apply i l,ha.apply j z]
  ring

theorem pairH_symm {a : Mat} (ha : a.IsSymm) (P Q : Array4) :
    pairH a P Q = pairH a Q P := by
  unfold pairH
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [swap_pairs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  rw [ha.apply i l,ha.apply j z,ha.apply r t]
  ring

private theorem product4 {a c u v : ℝ → ℝ} {a' c' u' v' t : ℝ}
    (ha : HasDerivWithinAt a a' (Ici 0) t) (hc : HasDerivWithinAt c c' (Ici 0) t)
    (hu : HasDerivWithinAt u u' (Ici 0) t) (hv : HasDerivWithinAt v v' (Ici 0) t) :
    HasDerivWithinAt (fun s => a s * c s * u s * v s)
      ((a' * c t + a t * c') * u t * v t + a t * c t * u' * v t + a t * c t * u t * v')
        (Ici 0) t := by
  rw [← add_mul]
  exact ((ha.mul hc).mul hu).mul hv

variable {R Λ M b t A : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {m : X → ℝ} {x : X}

namespace Evolution
variable (h : Evolution R Λ M b g k n)
include h

variable (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R)
include ht hx

theorem highK_rate :
    let a := (g t x)⁻¹
    let d := metricRate (g t) (k t) (n t) x
    let P := Karray (k t) x
    let Q := velocityK (g t) (k t) (n t) x
    HasDerivWithinAt (fun s => pairK (g s x)⁻¹ (Karray (k s) x) (Karray (k s) x))
      (coefficientK a d P + 2 * pairK a P Q) (Ici 0) t := by
  intro a d P Q
  have ha : a.IsSymm := ((h.slice t ht).metric.symmetric x hx).inv
  rw [show 2 * pairK a P Q = pairK a Q P + pairK a P Q by rw [pairK_symm ha Q P,two_mul],
    ← add_assoc]
  unfold coefficientK pairK
  simp only [← Finset.sum_add_distrib]
  repeat' refine HasDerivWithinAt.fun_sum fun _ _ => ?_
  exact product4 (h.has_dtInverse ht hx _ _) (h.has_dtInverse ht hx _ _)
    (h.has_dtK ht hx _ _ _) (h.has_dtK ht hx _ _ _)

theorem highH_rate :
    let a := (g t x)⁻¹
    let d := metricRate (g t) (k t) (n t) x
    let P := Harray (g t) x
    let Q := velocityH (k t) (n t) x
    HasDerivWithinAt (fun s => pairH (g s x)⁻¹ (Harray (g s) x) (Harray (g s) x))
      (coefficientH a d P + 2 * pairH a Q P) (Ici 0) t := by
  intro a d P Q
  have ha : a.IsSymm := ((h.slice t ht).metric.symmetric x hx).inv
  rw [show 2 * pairH a Q P = pairH a Q P + pairH a P Q by rw [pairH_symm ha P Q,two_mul],
    ← add_assoc]
  unfold coefficientH pairH
  simp only [← Finset.sum_add_distrib]
  repeat' refine HasDerivWithinAt.fun_sum fun _ _ => ?_
  exact product4 ((h.has_dtInverse ht hx _ _).mul (h.has_dtInverse ht hx _ _))
    (h.has_dtInverse ht hx _ _) (h.has_dtH ht hx _ _ _ _) (h.has_dtH ht hx _ _ _ _)

end Evolution
end Curvature.Restart.Exterior
