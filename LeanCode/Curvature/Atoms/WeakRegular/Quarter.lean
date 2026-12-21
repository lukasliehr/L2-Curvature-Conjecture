import Curvature.Heat.Resolvent
import Curvature.Heat.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The half-order range norm

Definition 36.3 (`st:strategyoftheproof:weakly-regular`). Use the
fourth root of the ambient resolvent. A point of the half-order space
stores the unique preimage, which gives its exact Hilbert norm.
-/

open scoped Real

noncomputable section

namespace Curvature.Heat.ClosedForm

def quarterSymbol : C(Y,ℝ) :=
  ⟨fun r => √(√(r : ℝ)),Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
    continuous_subtype_val)⟩

theorem quarterSymbol_apply (r : Y) : quarterSymbol r = (r : ℝ) ^ (1 / 4 : ℝ) := by
  change √(√(r : ℝ)) = _
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul r.property.1]
  norm_num

theorem quarterSymbol_pow : quarterSymbol ^ 4 = coord := by
  ext r
  change (√(√(r : ℝ))) ^ 4 = (r : ℝ)
  rw [show (4 : ℕ) = 2 * 2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt r.property.1]

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (F : ClosedForm H V)

def quarter : H →L[ℂ] H := F.resolvent_positiveContraction.calculus quarterSymbol

theorem quarter_pow : F.quarter ^ 4 = F.resolvent := by
  rw [quarter,← map_pow,quarterSymbol_pow,IsPositiveContraction.calculus_coord]

theorem quarter_injective : Function.Injective F.quarter := by
  intro x y he
  apply F.resolvent_injective
  rw [← F.quarter_pow,show (4 : ℕ) = 3 + 1 from rfl,pow_succ]
  exact congrArg (F.quarter ^ 3 : H →L[ℂ] H) he

/-- The preimage model of the range, with a separate Hilbert norm. -/
structure Half (F : ClosedForm H V) where
  preimage : H

namespace Half

private def equiv : F.Half ≃ H where
  toFun := Half.preimage
  invFun := Half.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : NormedAddCommGroup F.Half :=
  letI := (equiv F).addCommGroup
  NormedAddCommGroup.induced _ _ (equiv F).addEquiv (equiv F).injective

instance : InnerProductSpace ℂ F.Half :=
  letI := (equiv F).module ℂ
  InnerProductSpace.induced ((equiv F).linearEquiv ℂ)

def repr : F.Half ≃ₗᵢ[ℂ] H where
  toLinearEquiv := (equiv F).linearEquiv ℂ
  norm_map' _ := rfl

instance : CompleteSpace F.Half := (repr F).toIsometryEquiv.completeSpace

end Half

def halfInclusion : F.Half →L[ℂ] H := F.quarter.comp (Half.repr F).toLinearIsometry.toContinuousLinearMap

theorem halfInclusion_injective : Function.Injective F.halfInclusion :=
  F.quarter_injective.comp (Half.repr F).injective

theorem half_range : F.halfInclusion.range = F.quarter.range := by
  apply SetLike.ext
  intro x
  exact ⟨fun ⟨u,hu⟩ => ⟨u.preimage,hu⟩,fun ⟨v,hv⟩ => ⟨⟨v⟩,hv⟩⟩

theorem half_norm (u : F.Half) (x : H) (h : F.halfInclusion u = F.quarter x) :
    ‖u‖ = ‖x‖ := congrArg (fun y : H => ‖y‖) (F.quarter_injective h)

end Curvature.Heat.ClosedForm
