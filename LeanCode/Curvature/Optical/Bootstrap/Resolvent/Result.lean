import Curvature.Optical.Bootstrap.Resolvent.Data
import Curvature.Optical.Bootstrap.Resolvent.Comparison

/-!
# Full differentiated lists in the two applications

For `st:fd112-2:shear` and `st:fd112-2:torsion` keep the known error
separate from the linear image of the unknown field. No mixed bound
on that field is used to assert the product L² equation.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy energy_finite_iff)
open Massive (Xq)
open Massive.EnergyProduct (restrict)
open Massive.FaceTraces.Inputs (grad)
open Massive.Besov (Bulk)
open Sobolev (Gradient HasWeakDeriv)
open Heat (Profiles)
open Heat.Parameter (Time)
attribute [local instance] InnerProductSpace.complexToReal

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {Z W : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {D : Massive.Block W} (S : Summand r Z D)

local notation "Iᵣ" => ListSpace r
local notation "Gᵣ" => Gradient 2 (ListSpace r)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

/-- A real full-list operator on the unweighted product space. -/
structure Bounded {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (C : Cutoff) (s B : ℝ) (T : Slab s Z →L[ℝ] Slab s Y) : Prop where
  bound : ‖T‖ ≤ B
  fourier : ∀ b, mixed C s (T b) ≤ ENNReal.ofReal B * mixed C s b

structure Result (F : PlaneEvent → Iᵣ) (b : PlaneEvent → Z) (B : ℝ)
    (P G : PlaneEvent → Gᵣ) (d : Slab s Gᵣ) (T : Slab s Z →L[ℝ] Slab s Gᵣ) : Prop where
  primitive : StronglyMeasurable P
  error : StronglyMeasurable G
  weak : Hodge.WeakTime s P d
  mem : MemLp G 2 (slab s)
  last : MemLp b 2 (slab s)
  equation : gradient A F =ᵐ[slab s] fun x => d x + G x + T (last.toLp b) x
  operator : Bounded C s B T
  estimate : energy s P + mixed C s G ≤ ENNReal.ofReal (B * η)

def HasResult (F : PlaneEvent → Iᵣ) (b : PlaneEvent → Z) (B : ℝ) :=
  ∃ P G d T, Result A F b B P G d T

end Curvature.Optical.Bootstrap.Resolvent

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff)
open Sharp.Frame (ListSpace)
open Sobolev (Gradient)

variable {C : Cutoff} {p : Heat.Profiles} {K₀ h η s B : ℝ} {A : SmallFace C p K₀ h η s}
    {r : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {F : PlaneEvent → ListSpace r} {b : PlaneEvent → Z}
    {P G : PlaneEvent → Gradient 2 (ListSpace r)} {d : Slab s (Gradient 2 (ListSpace r))}
    {T : Slab s Z →L[ℝ] Slab s (Gradient 2 (ListSpace r))}

theorem Result.intrinsic (H : Result A F b B P G d T) (hr : r = 1 ∨ r = 2) :
    gradientEnergy A P + mixed C s G ≤ ENNReal.ofReal (energyCost K₀ * B * η) := by
  have he := energyCost_one K₀
  rw [mul_assoc,ENNReal.ofReal_mul (zero_le_one.trans he)]
  refine le_trans ?_ (mul_le_mul_right H.estimate _)
  rw [mul_add]
  exact add_le_add (gradient_comparison A hr P).2
    (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr he))

end Curvature.Optical.Bootstrap.Resolvent
