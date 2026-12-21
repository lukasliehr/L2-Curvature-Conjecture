import Curvature.Bel.Conventions.Dual
import Curvature.Tensor.Insert

/-!
# Insertion and the two spatial forms

Definition 19.1 (`st:bel:conventions`), (C4) and (C5). In particular
the magnetic form is defined using the dual even before imposing
a Weyl hypothesis.
-/

open Module
noncomputable section

namespace Curvature.Bel
open Tensor Tensor.WeightedContractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V}

def insertLast (F : Tensor V 0 4) (v : V) : Tensor V 0 3 := Tensor.insert 3 v F

theorem insertLast_apply (F : Tensor V 0 4) (x y z v : V) :
    covariantEquiv V 3 (insertLast F v) ![x,y,z] = value F x y z v := by
  unfold insertLast value
  induction F using Tensor.induction (finBasis ℝ V) with
  | zero => simp
  | add A B hA hB => simp [hA,hB]
  | smul a A hA => simp [hA]
  | elem u w =>
    rw [insert_elementary,map_smul,smul_apply,smul_eq_mul,
      covariantEquiv_elementary,covariantEquiv_elementary,Fin.prod_univ_four,
      Fin.prod_univ_three]
    change w 3 v * (w 0 x * w 1 y * w 2 z) = w 0 x * w 1 y * w 2 z * w 3 v
    exact mul_comm _ _

/-- The spatial hyperplane, as a submodule in the original fibre. -/
abbrev spatial (L : V ≃ₗ[ℝ] Dual ℝ V) (T : V) := LinearMap.ker (L T)

def spatialVector (hb : Observer.LorentzFrame L.toLinearMap b 0) (i : Spatial) :
    spatial L (b 0) :=
  ⟨b i.succ, by
    change L.toLinearMap (b 0) (b i.succ) = 0
    rw [hb, if_neg (Ne.symm (Fin.succ_ne_zero i))]⟩

def electric (L : V ≃ₗ[ℝ] Dual ℝ V) (T : V) (F : Tensor V 0 4) :
    MultilinearMap ℝ (fun _ : Fin 2 => spatial L T) ℝ :=
  (((covariantEquiv V 4 (permute (Equiv.swap 1 2) F)).curryLeft T).curryLeft T).compLinearMap
    (fun _ => (spatial L T).subtype)

def magnetic (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) (T : V)
    (F : Tensor V 0 4) : MultilinearMap ℝ (fun _ : Fin 2 => spatial L T) ℝ :=
  electric L T (leftDual L o F)

theorem electric_apply (L : V ≃ₗ[ℝ] Dual ℝ V) (T : V) (F : Tensor V 0 4) (x y : spatial L T) :
    electric L T F ![x,y] = value F T x T y := by
  rw [electric,MultilinearMap.compLinearMap_apply,MultilinearMap.curryLeft_apply,
    MultilinearMap.curryLeft_apply,permute_apply,value]
  exact congrArg (covariantEquiv V 4 F) (by funext a; fin_cases a <;> rfl)

theorem magnetic_apply (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) (T : V)
    (F : Tensor V 0 4) (x y : spatial L T) :
    magnetic L o T F ![x,y] = value (leftDual L o F) T x T y :=
  electric_apply _ _ _ _ _

theorem electric_frame (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (F : Tensor V 0 4) (i j : Spatial) :
    electric L (b 0) F ![spatialVector hb i,spatialVector hb j] =
      WeylArray.E (entries b F) i j := by
  rw [electric_apply,WeylArray.E,Matrix.of_apply,entries_apply]
  rfl

theorem magnetic_frame (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) (F : Tensor V 0 4) (i j : Spatial) :
    magnetic L o (b 0) F ![spatialVector hb i,spatialVector hb j] =
      WeylArray.E (entries b (leftDual L o F)) i j :=
  electric_frame hb _ i j

end Curvature.Bel
