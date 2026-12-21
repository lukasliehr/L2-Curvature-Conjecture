import Curvature.Initial.ForcedStrip

/-!
# Scalar multiplication on horizontal distributions

In `st:initial-angular:lapse-multipliers`, the same multiplier acts
on every Cartesian component. The scalar plan has no contractions,
and its action on compact tests is ordinary multiplication even
when the input has negative order.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Distributions
noncomputable section

namespace Curvature.Initial.ForcedStrip.LapseMultipliers
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (Horizontal)
open Leaf (Row rowSize CompactTest)
open Sobolev.VectorDistribution (complexInjection)

def scalarSlot : Slot 0 0 := (Fin.elim0,Fin.elim0)

def plan : Leaf.Layout.Plan 0 0 0 0 0 0 where
  n := 0
  paired := Equiv.equivOfIsEmpty _ _
  source := fun i => Fin.elim0 i

def coefficientField (f : Ambient → ℝ) : Leaf.ComplexField 0 0 := fun _ x => (f x : ℂ)

theorem plan_matrix (g : Field) (F : Phase) (w : Sphere) (s : ℝ)
    (f : Ambient → ℝ) (i j : Slot 0 0) (y : Plane) :
    plan.row g F w s (coefficientField f) i j y = (F.pullScalar w f s y : ℂ) := by
  simp [Leaf.Layout.Plan.row,Leaf.Layout.Plan.matrix,Leaf.Layout.Plan.weight,plan,
    coefficientField,Fintype.sum_subsingleton _ scalarSlot,Phase.pullScalar]

structure Action (C b : ℝ) (m : Plane → ℂ) where
  op : Horizontal b →L[ℂ] Horizontal b
  estimate : ∀ u, ‖op u‖ₑ ≤ ENNReal.ofReal C * ‖u‖ₑ
  distribution : ∀ u (φ : CompactTest), ∃ ψ : CompactTest, (∀ y, ψ y = φ y * m y) ∧
    (complexInjection b (op u)).val φ = (complexInjection b u).val ψ
  smooth : ∀ {f : Plane → ℂ} {u}, ContDiff ℝ ∞ f → Norms.Represents f u →
    Norms.Represents (fun y => m y * f y) (op u)

theorem Action.components {C b : ℝ} {m : Plane → ℂ} (A : Action C b m)
    {ι : Type*} [Fintype ι] (z : Row ι b) :
    rowSize (fun i => A.op (z i)) ≤ ENNReal.ofReal C * rowSize z := by
  rw [rowSize,rowSize,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => A.estimate _

theorem action_of_map {CL C s b : ℝ} {g : Field} {F : Phase} {w : Sphere}
    {f : Ambient → ℝ}
    (A : Leaf.MultiplierMap CL g F w s b (coefficientField f) plan)
    (hc : ENNReal.ofReal CL * Leaf.coefficient g F w s (coefficientField f) ≤ ENNReal.ofReal C) :
    Nonempty (Action C b (fun y => (F.pullScalar w f s y : ℂ))) := by
  let L : Horizontal b →L[ℂ] Row (Slot 0 0) b :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ _
  let P : Row (Slot 0 0) b →L[ℂ] Horizontal b := ContinuousLinearMap.proj scalarSlot
  refine ⟨⟨P.comp (A.op.comp L),?_,?_,?_⟩⟩
  · intro u
    change ‖A.op (L u) scalarSlot‖ₑ ≤ _
    have he := (A.estimate (L u)).trans (mul_le_mul_left hc _)
    simp only [rowSize,Fintype.sum_subsingleton _ scalarSlot] at he
    exact he
  · intro u φ
    obtain ⟨ψ,hψ,he⟩ := A.distribution (L u) scalarSlot φ
    refine ⟨ψ scalarSlot,fun y => ?_,?_⟩
    · rw [hψ,plan_matrix]
    rw [Fintype.sum_subsingleton _ scalarSlot] at he
    exact he
  · intro z u hz hu
    have hh := A.smooth (z := fun _ => z) (Z := L u) ⟨fun _ => hz,fun _ => hu⟩ scalarSlot
    have he (y) : plan.product (g (F.X w (s,y))) (fun i => coefficientField f i (F.X w (s,y)))
        (fun _ => z y) scalarSlot = (F.pullScalar w f s y : ℂ) * z y := by
      rw [Leaf.Layout.Plan.product,Fintype.sum_subsingleton _ scalarSlot]
      exact congrArg (· * z y) (plan_matrix g F w s f scalarSlot scalarSlot y)
    simp_rw [he] at hh
    exact hh

end Curvature.Initial.ForcedStrip.LapseMultipliers
