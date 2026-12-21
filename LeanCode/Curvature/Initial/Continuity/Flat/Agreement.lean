import Curvature.Initial.Continuity.Flat.Fields
import Curvature.Initial.Continuity.Bootstrap
import Curvature.Initial.Local.Maximal.Union

/-!
# Existence and agreement on the affine part of the strip

For `st:initial-cont:flat-start`, the affine solution already provides
an admissible finite endpoint. Form the maximal union and compare
on each closed subinterval of the intersection.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity.Flat
open Parabolic
open Parabolic.Graph
open Parabolic.Continuation (domain ε₀_pos)
open Local.Maximal (domain_prefix ofPath slice_order)

variable {g k : Field} {S : WithTop ℝ} {s : ℝ}

theorem affine_prefix : Prefix (-1) Prod.fst (fun _ => 1) :=
  ⟨by norm_num,by norm_num,fun _ => rfl,fun _ _ => one_pos,
    -1,by norm_num,le_rfl,contDiffOn_fst,fun t _ _ => (hasDerivAt_id' t).hasDerivWithinAt⟩

def affine_solution (D : Local.Prepared 1 g k) : Local.Solution g k (-2) (times (-1)) where
  first := ⟨left_mem_Icc.mpr (by norm_num),fun _ ht => ht.1⟩
  path := zeroPath _
  dt := fun _ => 1
  regular := by
    have he : (zeroPath (times (-1))).height = Prod.fst := funext (height _)
    rw [he]
    exact ⟨by rw [times,interior_Icc]; exact nonempty_Ioo.mpr (by norm_num),
      affine_prefix.spatial_regular,affine_prefix.time⟩
  equation := fun w hw => (rhs_one D hw.1.2 (fun y => height _ (w.1,y)) w.2).symm

theorem admissible (D : Local.Prepared 1 g k) :
    (-1:ℝ) ∈ Local.endpoints g k (-2) (fun _ => 0) := by
  let J := domain (-2) ((-1:ℝ) : WithTop ℝ)
  have he (t : ℝ) (ht : t ∈ J) : t ≤ -1 := (WithTop.coe_lt_coe.mp ht.2).le
  have hp : Local.Maximal.Solves g k (zeroPath J) :=
    fun t ht y => solves D t (he t ht) y
  let u := ofPath (WithTop.coe_lt_coe.mpr (by norm_num : (-2:ℝ) < -1)) (zeroPath J) hp
  refine ⟨u,fun y => ?_,fun t ht y => ?_,fun t ht y => ?_⟩
  · exact (height J (-2,y)).trans (add_zero _).symm
  · rw [slope_zero (f := u.f) (s := t) (fun x => height J (t,x)),norm_zero]
    exact ε₀_pos
  · rw [u.equation_at ht,rhs_one (f := u.f) D (he t ht) (fun x => height J (t,x))]
    exact one_pos

theorem existence (D : Local.Prepared 1 g k) : ∃ S, Nonempty (Incoming g k S) :=
  Local.Maximal.union D ⟨-1,admissible D⟩

variable (u : Incoming g k S) (D : Local.Prepared 1 g k)
include D

theorem agree (hs : s ∈ domain (-2) S) (hs' : s ≤ -1) (y : Plane) :
    u.solution.f (s,y) = s := by
  have hh := u.agree D (zeroPath (times s)) (domain_prefix hs) Subset.rfl
    (fun t ht y => solves D t (ht.2.trans hs') y)
    (fun y => (height _ (-2,y)).trans (add_zero _).symm)
  exact (hh (show (s,y) ∈ box s from ⟨right_mem_Icc.mpr hs.1,trivial⟩)).trans (height _ _)

theorem speed_one (hs : s ∈ domain (-2) S) (hs' : s ≤ -1) (y : Plane) :
    u.solution.dt (s,y) = 1 :=
  (u.solution.equation_at hs y).trans (rhs_one D hs' (agree u D hs hs') y)

theorem order_zero (hs : s ∈ domain (-2) S) (hs' : s ≤ -1) (j : ℕ) :
    u.solution.path.order j s = 0 :=
  slice_order u.solution.path (zeroPath (times s)) hs (right_mem_Icc.mpr hs.1)
    (fun y => (agree u D hs hs' y).trans (height (times s) (s,y)).symm) j

theorem collar (hS : ((-1:ℝ) : WithTop ℝ) < S) :
    Collar g k u.solution.f u.solution.dt := by
  have hi := domain_prefix (show (-1:ℝ) ∈ domain (-2) S from ⟨by norm_num,hS⟩)
  exact ⟨D,fun _ hs => agree u D (hi hs) hs.2,
    fun w hw => speed_one u D (hi hw.1) hw.1.2 w.2⟩

end Curvature.Initial.Continuity.Flat
