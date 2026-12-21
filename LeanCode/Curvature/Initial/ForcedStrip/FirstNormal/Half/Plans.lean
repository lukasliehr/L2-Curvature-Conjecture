import Curvature.Initial.ForcedStrip.LapseMultipliers
import Curvature.Initial.ForcedStrip.Levels.Joint

/-!
# The contractions in the half-order normal estimate

For `st:initial-angular:W-bounds`, pair an ambient vector with
a scalar, a second vector, or the two covariant slots of θ.
Pairing the free slot of θ with the dual of the output raises the
index with the inverse of the fixed metric.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal.Half
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field Mat)
open Continuity (frame length times)
open Low (vectorSize)
open Norms (leafH leafLp stripLp componentsH components magnitude mixedH mixedComponents
  mixedLp timeLp timeMeasure timeSup multiplier stripSup)
open Sobolev (sum_coord_axis axis)
open LapseMultipliers (scalar scalarSlot vector vectorIndex p reciprocal)
open Phase (coordinate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

open Leaf.Layout

def smulPlan : Plan 1 0 0 0 1 0 where
  n := 1
  paired := {
    toFun := Sum.elim (fun i => .inl (.inl (.inl i))) (fun i => .inr (.inl i))
    invFun := Sum.elim (Sum.elim (Sum.elim Sum.inl Fin.elim0)
      (Sum.elim Fin.elim0 Fin.elim0)) (Sum.elim Sum.inr Fin.elim0)
    left_inv := by rintro (i|i) <;> rfl
    right_inv := by rintro (((i|i)|(i|i))|(i|i)) <;> first | rfl | exact Fin.elim0 i }
  source := fun i => ⟨_,rfl⟩

def innerPlan : Plan 1 0 1 0 0 0 where
  n := 1
  paired := {
    toFun := Sum.elim (fun i => .inl (.inl (.inl i))) (fun i => .inl (.inr (.inl i)))
    invFun := Sum.elim (Sum.elim (Sum.elim Sum.inl Fin.elim0)
      (Sum.elim Sum.inr Fin.elim0)) (Sum.elim Fin.elim0 Fin.elim0)
    left_inv := by rintro (i|i) <;> rfl
    right_inv := by rintro (((i|i)|(i|i))|(i|i)) <;> first | rfl | exact Fin.elim0 i }
  source := fun i => ⟨_,rfl⟩

def shapePlan : Plan 1 0 0 2 1 0 where
  n := 2
  paired := {
    toFun := Sum.elim ![.inl (.inl (.inl 0)),.inl (.inr (.inr 1))]
      ![.inl (.inr (.inr 0)),.inr (.inl 0)]
    invFun := Sum.elim (Sum.elim (Sum.elim (fun _ => .inl 0) Fin.elim0)
      (Sum.elim Fin.elim0 ![.inr 0,.inl 1])) (Sum.elim (fun _ => .inr 1) Fin.elim0)
    left_inv := by rintro (i|i) <;> fin_cases i <;> rfl
    right_inv := by rintro (((i|i)|(i|i))|(i|i)) <;> fin_cases i <;> rfl }
  source := by intro i; fin_cases i <;> exact ⟨_,rfl⟩

def twoSlots : Fin 3 × Fin 3 ≃ Slot 0 2 where
  toFun i := (Fin.elim0,![i.1,i.2])
  invFun I := (I.2 0,I.2 1)
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) (funext fun i => by fin_cases i <;> rfl)

theorem smul_plan (G : Mat 3) (u : Ambient) (t : ℝ) (i : Slot 1 0) :
    smulPlan.product G (fun j => (LapseMultipliers.vector u j : ℂ)) (fun _ => (t : ℂ)) i =
      (LapseMultipliers.vector (t • u) i : ℂ) := by
  rw [Plan.product,Fintype.sum_subsingleton _ scalarSlot,Plan.matrix,← vectorIndex.symm.sum_comp]
  simp [Plan.weight,smulPlan,variance,indices,link,Leaf.Layout.read,Leaf.Layout.vector,
    vectorIndex,LapseMultipliers.vector,apply_ite Complex.ofReal,mul_ite,mul_comm]

theorem inner_plan (G : Mat 3) (u z : Ambient) (i : Slot 0 0) :
    innerPlan.product G (fun j => (LapseMultipliers.vector u j : ℂ)) (fun j => (LapseMultipliers.vector z j : ℂ)) i =
      (form G u z : ℂ) := by
  rw [Plan.product,← vectorIndex.symm.sum_comp,RicciCoordinates.form_apply]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Plan.matrix,← vectorIndex.symm.sum_comp,Finset.sum_mul,Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp [Plan.weight,innerPlan,variance,indices,link,Leaf.Layout.read,Leaf.Layout.vector,vectorIndex,
    LapseMultipliers.vector,mul_assoc]

private theorem coordinate_sharp {G : Mat 3} (hp : G.PosDef) (u : Ambient) (i : Fin 3) :
    u i = ∑ j, G⁻¹ j i * form G u (axis j) := by
  let L : Ambient →L[ℝ] ℝ := EuclideanSpace.proj i
  have he := congrArg L (Continuity.frame_resolution hp u)
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  refine he.symm.trans ?_
  simp_rw [RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian) _ u]
  rw [frame_product hp]
  simp [L,axis,mul_ite]

theorem shape_plan (F : Phase) (g : Field) (w : Sphere) (x u : Ambient)
    (hp : ∀ y, (g y).PosDef) (i : Slot 1 0) :
    shapePlan.product (g x) (fun j => (LapseMultipliers.vector u j : ℂ))
      (fun j => (F.thetaArray g w x j : ℂ)) i =
      (LapseMultipliers.vector (F.shape g w x u) i : ℂ) := by
  have hm (j : Fin 3) : form (g x) (F.shape g w x u) (axis j) =
      ∑ l, u l * F.theta g w x (axis l) (axis j) := by
    have he : form (g x) (F.shape g w x u) (axis j) = F.thetaForm g w x u (axis j) :=
      F.shape_pair hp w x u _
    rw [he]
    conv_lhs => rw [← sum_coord_axis u]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Phase.thetaForm_apply]
  change _ = (F.shape g w x u (i.1 0) : ℂ)
  rw [Plan.product,← twoSlots.sum_comp,Fintype.sum_prod_type,coordinate_sharp (hp x)]
  simp only [hm,Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Plan.matrix,← vectorIndex.symm.sum_comp]
  simp [Plan.weight,shapePlan,variance,indices,link,Leaf.Layout.read,Leaf.Layout.vector,vectorIndex,
    LapseMultipliers.vector,twoSlots,Fin.prod_univ_two,Phase.thetaArray,apply_ite Complex.ofReal,ite_mul]
  ring

end Curvature.Initial.ForcedStrip.FirstNormal.Half
