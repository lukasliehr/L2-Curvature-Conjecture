import Curvature.Registration.Prefix.Jets.Components
import Curvature.Geometry.ObserverComparison

/-!
# Scalar derivatives of all ambient components

For `jet:trace`, evaluate the moving-frame formula before passing to
the graph. Bound each of the finitely many entries and sum at the
end, retaining a uniform factor that depends only on the rank.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Model)
open SpatialCap (times)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
namespace JetTrace

theorem single_le {ι : Type*} [Fintype ι] (z : ι → ℝ) (i : ι) :
    |z i| ≤ ScalarRegion.arrayLength z := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun j => z j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem sum_bound {ι : Type*} [Fintype ι] {f : ι → ℝ} {a : ℝ} (h : ∀ i, |f i| ≤ a) :
    |∑ i, f i| ≤ Fintype.card ι * a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

def angle (F : FamilyConstants) := √(1 + 4*F.Λ^2)
def rankCost (F : FamilyConstants) (j : ℕ) := angle F ^ (4+j)
def speed (F : FamilyConstants) := 4 * angle F
def slots (j : ℕ) : ℝ := ((4+j:ℕ) : ℝ) * 4

theorem angle_ge (F : FamilyConstants) : 1 ≤ angle F :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg F.Λ])

theorem angle_pos (F : FamilyConstants) : 0 < angle F := zero_lt_one.trans_le (angle_ge F)
theorem rankCost_pos (F : FamilyConstants) (j : ℕ) : 0 < rankCost F j := pow_pos (angle_pos F) _
theorem speed_pos (F : FamilyConstants) : 0 < speed F := mul_pos (by norm_num) (angle_pos F)
theorem slots_pos (j : ℕ) : 0 < slots j := by unfold slots; positivity

end JetTrace

namespace UnitSlab
open JetTrace

variable (R : UnitSlab true)

def sizeAt (q : ℕ) (p : R.M) := ScalarRegion.arrayLength (fun j => R.w q j p)
theorem sizeAt_nonneg (q : ℕ) (p : R.M) : 0 ≤ R.sizeAt q p := Real.sqrt_nonneg _

theorem A_component (a b c : Slot) (p : R.M) :
    |R.C.A a p b c| ≤ R.arrayLength R.C.A p := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun i => R.C.A a p b i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans
    ((Finset.single_le_sum (f := fun i => ∑ j, R.C.A a p i j ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, R.C.A i p j k ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ a)))

end UnitSlab
end Curvature.Registration
