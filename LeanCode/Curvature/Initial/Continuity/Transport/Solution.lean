import Curvature.Initial.Continuity.Transport.Connection
import Curvature.Initial.Continuity.Transport.Fourier
import Curvature.Initial.Continuity.Bootstrap
import Curvature.Initial.Local.Maximal.Union

/-!
# Transport of admissible times

Lemma 53.30. The construction acts on a half-open interval carrying
a solution and its endpoint jets. Applying it with the transpose
gives equality of the sets of admissible finite endpoints.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Transport
open Parabolic
open Parabolic.Graph (Field Label Plane Ambient spatial slope hessian rhs Φ q X)
open Parabolic.Continuation (domain)
open Sobolev (Domain axis)
open RicciCoordinates (Mat form field grad)
open Rotation (block block_apply block_orthogonal)
open Local (rotate endpoints)
local notation "op" => euclideanOperator
set_option maxHeartbeats 370000
set_option backward.isDefEq.respectTransparency false

variable {a : ℝ} {S T : WithTop ℝ} {g k : Field} {P : Mat 2}
    (hp : Pᵀ * P = 1) (h : Local.Prepared 1 g k)

theorem path_eq (hp : Pᵀ * P = 1) (u : Continuation.Solution g k a S) :
    (path (iso hp) u.path).height = height P u.f :=
  funext fun w => path_value (iso hp) u.path w.1 w.2

def moved (hp : Pᵀ * P = 1) (h : Local.Prepared 1 g k) (u : Continuation.Solution g k a S) :
    Continuation.Solution (rotate (block P) g) (rotate (block P) k) a S :=
  Local.Maximal.ofPath (g := rotate (block P) g) (k := rotate (block P) k) u.span (path (iso hp) u.path) (by
    intro t ht y
    rw [path_eq hp u,equation hp h.toData u.regular.spatial ht]
    exact u.time_derivative ht (op P y))

theorem moved_value (u : Continuation.Solution g k a S) (t : ℝ) (y : Plane) :
    (moved hp h u).f (t,y) = u.f (t,op P y) := path_value (iso hp) u.path t y

theorem moved_speed (u : Continuation.Solution g k a S) {t : ℝ} (ht : t ∈ domain a S)
    (y : Plane) : (moved hp h u).dt (t,y) = u.dt (t,op P y) :=
  by
    rw [(moved hp h u).equation_at ht, u.equation_at ht]
    change rhs _ _ (path (iso hp) u.path).height (t,y) = _
    rw [path_eq hp u,equation hp h.toData u.regular.spatial ht]

theorem moved_slope (u : Continuation.Solution g k a S) {t : ℝ} (ht : t ∈ domain a S)
    (y : Plane) : ‖slope (moved hp h u).f (t,y)‖ = ‖slope u.f (t,op P y)‖ := by
  change ‖slope (path (iso hp) u.path).height (t,y)‖ = _
  rw [path_eq hp u,gradient P u.regular.spatial ht]
  exact norm_map (P := Pᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.mp hp) _

include hp h

theorem admissible :
    endpoints g k a 0 ⊆ endpoints (rotate (block P) g) (rotate (block P) k) a 0 := by
  rintro b ⟨u,h₀,hs,hd⟩
  refine ⟨moved hp h u,fun y => (moved_value hp h u a y).trans (h₀ (op P y)),?_,?_⟩
  · intro t ht y
    rw [moved_slope hp h u ht]
    exact hs t ht _
  · intro t ht y
    rw [moved_speed hp h u ht]
    exact hd t ht _

omit h in
theorem undo (f : Field) : rotate (block Pᵀ) (rotate (block P) f) = f := by
  funext x
  rw [← block_transpose,rotate,rotate,transpose_transpose,
    transpose_right (block_orthogonal hp)]
  have he := mul_eq_one_comm.mp (block_orthogonal hp)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.one_mul,Matrix.mul_assoc,he,Matrix.mul_one]

theorem times_eq :
    endpoints g k a 0 = endpoints (rotate (block P) g) (rotate (block P) k) a 0 := by
  have ht : (Pᵀ)ᵀ * Pᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hp
  have he := admissible (a := a) ht (Rotation.prepared (block_orthogonal hp) h)
  rw [undo hp,undo hp] at he
  exact Subset.antisymm (admissible hp h) he

theorem maximal_time (u : Incoming g k S)
    (v : Incoming (rotate (block P) g) (rotate (block P) k) T) : S = T := by
  have hu := u.supremum
  change IsLUB ((fun b : ℝ => (b : WithTop ℝ)) '' endpoints g k (-2) 0) S at hu
  rw [times_eq hp h] at hu
  exact hu.unique v.supremum

theorem maximal_value (u : Incoming g k S)
    (v : Incoming (rotate (block P) g) (rotate (block P) k) T)
    {t : ℝ} (ht : t ∈ domain (-2) S) (y : Plane) :
    v.solution.f (t,y) = u.solution.f (t,op P y) := by
  have he := maximal_time hp h u v
  have hm : t ∈ domain (-2) (min T S) := by rw [← he,min_self]; exact ht
  rw [← moved_value hp h u.solution t y]
  exact Continuation.Solution.unique (Rotation.prepared (block_orthogonal hp) h).continuation
    v.solution (moved hp h u.solution)
    (fun z => (v.initial z).trans ((moved_value hp h u.solution _ z).trans (u.initial (op P z))).symm)
    (show (t,y) ∈ Graph.strip (domain (-2) (min T S)) from ⟨hm,mem_univ _⟩)

end Curvature.Initial.Continuity.Transport
