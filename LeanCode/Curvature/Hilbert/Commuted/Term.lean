import Curvature.Hilbert.Commuted.Product
import Curvature.Hilbert.Commuted.Jets

/-!
# Distributing a new derivative

A term stores both derivative counts and the slot operation.
The scalar jet always has at least one derivative. Consequently
at order m the curvature order is strictly less than m.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor Tensor.WeightedContractions
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t u : ℕ} {p : M}
local notation "b" => Initial.basis
local notation "Rg" => Tensor.RegularOn b ∞
local notation "D" => Tensor.covariantDerivative b hg.toSmoothMetric

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] tangent
variable {m : ℕ}

inductive Term (m : ℕ) : Type
  | mk (a q : ℕ) (hq : 0 < q) (ha : a+q = m) (op : Op (4+a) q m)

namespace Term

def value (w : M → ℝ) : Term m → Field X M 0 m
  | .mk a q _ _ op => op.field hg (hg.jetTensor a) (jet hg w q)

def left : Term m → Term (m+1)
  | .mk a q hq ha op => .mk (a+1) q hq (by omega) op.left

def right : Term m → Term (m+1)
  | .mk a q hq ha op => .mk a (q+1) (by omega) (by omega) op.right

variable {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w)
include hw

theorem regular (t : Term m) : Rg (t.value hg w) univ := by
  cases t with
  | mk a q _ _ op => exact op.regular hg (curvature_regular hg a) (jet_regular hg hw q)

theorem derivative (t : Term m) :
    D (t.value hg w) = t.left.value hg w + t.right.value hg w := by
  cases t with
  | mk a q hq ha op =>
    rw [value,left,right,value,value,curvature_succ hg,jet_succ]
    exact op.derivative hg (curvature_regular hg a) (jet_regular hg hw q)

end Term

def advance (l : List (Term m)) : List (Term (m+1)) :=
  l.map Term.left ++ l.map Term.right

def total (w : M → ℝ) (l : List (Term m)) : Field X M 0 m :=
  (l.map (Term.value hg w)).sum

theorem total_append (w : M → ℝ) (l z : List (Term m)) :
    total hg w (l ++ z) = total hg w l + total hg w z := by
  rw [total,List.map_append,List.sum_append]
  rfl

theorem total_regular {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w) (l : List (Term m)) :
    Rg (total hg w l) univ := sum_regular _ (Term.regular hg hw) _

theorem derivative_total {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w) (l : List (Term m)) :
    D (total hg w l) = total hg w (advance l) := by
  rw [total,derivative_sum hg _ (Term.regular hg hw),advance,total_append,total,total,
    List.map_map,List.map_map]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,Term.derivative hg hw,ih]
    simp only [List.map_cons,List.sum_cons,Function.comp_apply]
    abel

end Curvature.Hilbert.Commuted
