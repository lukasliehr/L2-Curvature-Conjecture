import Curvature.Registration.Prefix.Trace.Estimate
import Curvature.ScalarRegion.ConnectionProducts.Frame

/-!
# Directional derivative of a curvature component

For `jet:trace`, expand in the adapted frame. One leading
curvature slot and all the moving-frame slots contribute.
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
namespace UnitSlab
open JetTrace

variable (R : UnitSlab true)

theorem derivative_component (q : ℕ) (J : Fin (4+q) → Slot) (a : Slot) (p : R.M) :
    |mvfderiv L (R.w q J) p (R.C.e a p)| ≤
      R.sizeAt (q+1) p + slots q * (R.arrayLength R.C.A p * R.sizeAt q p) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have he : mvfderiv L (R.w q J) p (R.C.e a p) =
      R.w (q+1) (Fin.cons (α := fun _ => Slot) a J) p +
      ∑ i, ∑ k, R.C.A a p k (J i) * R.w q (Function.update J i k) p :=
    ScalarRegion.ConnectionProducts.jet_derivative R.C b q J a p
  rw [he]
  refine (abs_add_le _ _).trans
    (add_le_add (single_le (fun j => R.w (q+1) j p) (Fin.cons (α := fun _ => Slot) a J)) ?_)
  rw [slots,mul_assoc]
  rw [← show (Fintype.card (Fin (4+q)) : ℝ) = ((4+q:ℕ) : ℝ) by simp,
    ← show (Fintype.card Slot : ℝ) = 4 by norm_num [Slot]]
  apply sum_bound
  intro i
  apply sum_bound
  intro k
  rw [abs_mul]
  exact mul_le_mul (R.A_component _ _ _ _) (single_le (fun j => R.w q j p) _)
    (abs_nonneg _) (Real.sqrt_nonneg _)

theorem along_bound {F : FamilyConstants} (q : ℕ) (J : Fin (4+q) → Slot)
    (p : R.M) (V : TangentSpace L p) (hv : ∀ i, |(R.C.frame p).repr V i| ≤ angle F) :
    |mvfderiv L (R.w q J) p V| ≤ speed F *
      (R.sizeAt (q+1) p + slots q * (R.arrayLength R.C.A p * R.sizeAt q p)) := by
  conv_lhs => rw [← (R.C.frame p).sum_repr V]
  rw [map_sum,speed,mul_assoc,← show (Fintype.card Slot : ℝ) = 4 by norm_num [Slot]]
  refine sum_bound fun i => ?_
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul (hv i) (R.derivative_component _ _ _ _) (abs_nonneg _) (angle_pos F).le

end UnitSlab

namespace Family.Base

open JetTrace
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Family.Base W F A)
variable {x : X}

theorem directional_bound (hx : x ∈ I.cut.B) {q j : ℕ} (hj : q+1 ≤ j)
    (J : Fin (4+q) → Slot) (V : TangentSpace L (I.graphPoint x))
    (hv : Observer.form (I.cap.R.g (I.graphPoint x)).toBilinForm (I.graphUnit x) V V = 1) :
    |mvfderiv L (I.cap.R.w q J) (I.graphPoint x) V| ≤ I.slopeBound j q x := by
  have hs : slots q ≤ slots j := by unfold slots; gcongr; omega
  exact (I.cap.R.along_bound q J _ V (I.graph_frame_bound hx V hv)).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (I.jetValue_le hx hj) (mul_le_mul_of_nonneg_right hs
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (speed_pos _).le)

theorem jetInput_le {p j : ℕ} (hp : 1 ≤ p) (hj : p ≤ j) :
    I.jetInput p ≤ ENNReal.ofReal (factor F M j) * I.J p := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  exact I.input_le_of_slope (fun _ hx => I.directional_bound hx hj) hj

end Family.Base
end Curvature.Registration
