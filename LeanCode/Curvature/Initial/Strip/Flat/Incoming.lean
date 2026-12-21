import Curvature.Initial.Strip.Flat.Basic

/-!
# Existence and maximality for the affine solution

For `st:PI-regx:forced-strip:theorem`, use the zero path at every
order on the entire incoming half-line. Every finite endpoint is
admissible. The common-interval comparison gives the same height
on any other solution from the incoming plane.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Strip.Flat
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ strip rhs)
open Continuity (Incoming times box)
open Continuity.Flat (zeroPath)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Local (rotate)
open Continuation (domain ε₀_pos)

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1)

theorem path_eq (J : Set ℝ) : (zeroPath J).height = Prod.fst :=
  funext (Continuity.Flat.height J)

include hQ in
theorem solves (J : Set ℝ) :
    Local.Maximal.Solves (rotate Q I) (rotate Q O) (zeroPath J) := by
  intro t _ y
  rw [rotate_I hQ,rotate_O,path_eq,rhs_one]
  exact (hasDerivAt_id' t).hasDerivWithinAt

def incoming : Incoming (rotate Q I) (rotate Q O) ⊤ where
  solution := Local.Maximal.ofPath (WithTop.coe_lt_top (-2:ℝ))
    (zeroPath (domain (-2) ⊤)) (solves hQ _)
  initial y := (Continuity.Flat.height _ (-2,y)).trans (add_zero _).symm
  slope s _ y := by
    change ‖Graph.slope (zeroPath (domain (-2) ⊤)).height (s,y)‖ < _
    rw [path_eq,slope_zero,norm_zero]
    exact ε₀_pos
  speed s _ y := by
    change 0 < rhs (rotate Q I) (rotate Q O) (zeroPath (domain (-2) ⊤)).height (s,y)
    rw [rotate_I hQ,rotate_O,path_eq,rhs_one]
    exact one_pos
  greatest _ _ := le_top

theorem height : (incoming hQ).solution.f = Prod.fst := path_eq _

theorem height_at (s : ℝ) (y : Plane) : (incoming hQ).solution.f (s,y) = s :=
  congrFun (height hQ) (s,y)

theorem dt : (incoming hQ).solution.dt = fun _ => 1 := by
  funext w
  change rhs (rotate Q I) (rotate Q O) (zeroPath (domain (-2) ⊤)).height w = 1
  rw [rotate_I hQ,rotate_O,path_eq,rhs_one]

theorem dt_at (s : ℝ) (y : Plane) : (incoming hQ).solution.dt (s,y) = 1 :=
  congrFun (dt hQ) (s,y)

theorem order_zero (j : ℕ) (s : ℝ) : (incoming hQ).solution.path.order j s = 0 := rfl

theorem collar : ∀ s ∈ times (-1), ∀ y, (incoming hQ).solution.f (s,y) = s :=
  fun s _ y => height_at hQ s y

include hQ

theorem admissible {b : ℝ} (hb : -2 < b) :
    b ∈ Local.endpoints (rotate Q I) (rotate Q O) (-2) (fun _ => 0) :=
  Local.Maximal.endpoint (incoming hQ) hb le_top

theorem unique {S : WithTop ℝ} (v : Incoming (rotate Q I) (rotate Q O) S) :
    S = ⊤ ∧ EqOn v.solution.f Prod.fst (strip (domain (-2) S)) := by
  refine ⟨Local.Maximal.eq_endpoint v (incoming hQ),?_⟩
  simpa only [min_eq_left le_top,height hQ] using
    Local.Maximal.unique v (rotated hQ) (incoming hQ)

theorem unique_solution {J : Set ℝ} (v : Local.Solution (rotate Q I) (rotate Q O) (-2) J)
    (hi : ∀ y, v.f (-2,y) = -2) : EqOn v.f Prod.fst (strip J) := by
  have he := Local.Maximal.unique_interval (rotated hQ) v
    (Local.Solution.ofHalfOpen (incoming hQ).solution)
    (fun y => (hi y).trans (height_at hQ (-2) y).symm)
  intro w hw
  have hx : w ∈ strip (J ∩ domain (-2) ⊤) :=
    ⟨⟨hw.1,v.first.2 hw.1,WithTop.coe_lt_top _⟩,hw.2⟩
  exact (he hx).trans (congrFun (height hQ) w)

theorem inverse (w : Label) (hw : -2 ≤ w.1) :
    Graph.phase 0 (domain (-2) ⊤) (incoming hQ).solution.f (Φ (incoming hQ).solution.f w) = w.1 := by
  have hp (z) (_ : z ∈ strip (domain (-2) ⊤)) : 0 < (incoming hQ).solution.dt z := by
    rw [dt]; exact one_pos
  rw [(incoming hQ).solution.regular.time.phase_apply hp 0
    (show w ∈ strip (domain (-2) ⊤) from ⟨⟨hw,WithTop.coe_lt_top _⟩,trivial⟩),zero_add]

theorem physical_inverse (w : Label) (hw : -2 ≤ w.1) :
    Graph.phase 0 (domain (-2) ⊤) (incoming hQ).solution.f (Φ (incoming hQ).solution.f w) =
      ⟪euclideanOperator Q (Φ (incoming hQ).solution.f w),euclideanOperator Q (axis 2)⟫ := by
  rw [inverse hQ w hw]
  exact ((congrFun (height hQ) w).symm.trans (Local.height_axis hQ rfl w.2 _).symm)

end Curvature.Initial.Strip.Flat
