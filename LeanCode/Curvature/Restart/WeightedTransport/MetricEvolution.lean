import Curvature.Restart.WeightedTransport.Time
import Curvature.Restart.WeightedTransport.Calculus

/-!
# Differentiating the first normal equation

The equation for H follows by taking two spatial derivatives of
the original equation. Local extensions justify both interchanges
with time at the initial endpoint.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Joint

variable {R : ℝ} {J : Set ℝ} {g k : ℝ → X → Mat}

theorem H (hg : Joint J R g) (p r i j : Idx) :
    Joint J R (fun t => Exterior.H (g t) p r i j) := by
  intro t ht x hx
  obtain ⟨A,U,ho,hm,hs,he⟩ := (((hg.coord i j).spatial r).spatial p) t ht x hx
  refine ⟨(fun z => (1/2:ℝ) * A z),U,ho,hm,contDiffOn_const.mul hs,?_⟩
  intro z hz
  exact congrArg ((1/2:ℝ) * ·) (he hz)

theorem K (hk : Joint J R k) (p i j : Idx) :
    Joint J R (fun t => Exterior.K (k t) p i j) := (hk.coord i j).spatial p

end Joint

open Transport
namespace Evolution
variable {R Λ M b t : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {x : X}
    (h : Evolution R Λ M b g k n) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R)

include h ht hx

theorem dtH (p r i j : Idx) :
    derivWithin (fun s => H (g s) p r i j x) (Ici 0) t =
      -n t x * part r (K (k t) p i j) x + F (k t) (n t) p r i j x := by
  let f := fun s y => g s y i j
  let w := fun y => k t y i j
  have hf : Joint (Ico 0 b) R f := h.g_smooth.coord i j
  have hw : ContDiffOn ℝ ∞ w (exterior R) := RicciCoordinates.coord_regular (h.slice t ht).k_smooth i j
  have hn := (h.slice t ht).n_smooth
  have hi := (((hf.spatial r).spatial p).has_time ht hx).const_mul (1/2)
  change derivWithin (fun s => (1/2:ℝ) * part p (part r (f s)) x) (Ici 0) t = _
  rw [hi.derivWithin (uniqueDiffOn_Ici _ _ ht.1),(hf.spatial r).comm ht hx]
  have he : EqOn (fun y => derivWithin (fun s => part r (f s) y) (Ici 0) t)
      (fun y => (-2 * part r (n t) y) * w y + (-2 * n t y) * part r w y) (exterior R) := by
    intro y hy
    refine (hf.comm ht hy r).trans ?_
    exact (part_congr hy (f := fun z => derivWithin (fun s => f s z) (Ici 0) t)
      (h := fun z => -2 * n t z * w z) (fun z hz => h.dtg t ht z hz i j) r).trans
      (((Diff.of_smooth hn hy r).scale (-2)).mul (Diff.of_smooth hw hy r)).2
  have hp := ((((Diff.of_smooth (smooth_part hn r) hx p).scale (-2)).mul
    (Diff.of_smooth hw hx p)).add (((Diff.of_smooth hn hx p).scale (-2)).mul
      (Diff.of_smooth (smooth_part hw r) hx p))).2
  rw [part_congr hx he,hp,exchange hw hx p r]
  change _ = -(n t x) * part r (part p w) x +
    (-part p (part r (n t)) x * w x - part p (n t) x * part r w x - part r (n t) x * part p w x)
  ring

theorem has_dtH (p r i j : Idx) :
    HasDerivWithinAt (fun s => H (g s) p r i j x)
      (-n t x * part r (K (k t) p i j) x + F (k t) (n t) p r i j x) (Ici 0) t := by
  rw [← h.dtH ht hx]
  exact (h.g_smooth.H p r i j).has_time ht hx

end Evolution
end Curvature.Restart.Exterior
