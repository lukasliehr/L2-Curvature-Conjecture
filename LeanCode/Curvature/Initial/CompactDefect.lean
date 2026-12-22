import Curvature.Initial.CompactDefect.Norm
import Curvature.FIO.Gap.Supported

/-!
# Bounded-radius affine comparison for a scalar symbol

Lemma `st:fd085-1:compact-defect`. The two operators act on the
entire closed-ball subspace of L². The same estimates on individual
representatives are given by `Data.bound`. Borel measurability of
the phase suffices throughout.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.CompactDefect
open Angular (Sphere Space)
open ScalarAssembly (BallSupport inverse inverse_spec)
open Bounds (D)
open FIO (Scalar frequency)

abbrev domain (R : ℝ) := FIO.Gap.supported volume (closedBall (0:Space) R)

variable {R : ℝ} (hR : 0 < R)

def input : domain R →ₗ[ℂ] D := Submodule.inclusion (by
  intro f hf
  refine ⟨R,hR,?_⟩
  filter_upwards [hf] with ξ he hx
  exact he fun hm => hx.not_ge (mem_closedBall_zero_iff.mp hm))

theorem input_support (f : domain R) : BallSupport (input hR f) R := by
  filter_upwards [f.property] with ξ he hx
  exact he fun hh => hx.not_ge (mem_closedBall_zero_iff.mp hh)

namespace Data
variable (d : Data)

def linear : domain R →ₗ[ℂ] Scalar where
  toFun f := (d.output_mem hR (input_support hR f)).toLp _
  map_add' f g := by
    refine Lp.ext (((d.output_mem hR (input_support hR (f+g))).coeFn_toLp).trans ?_)
    rw [map_add,map_add]
    exact (((d.output_mem hR (input_support hR f)).coeFn_toLp.add
      (d.output_mem hR (input_support hR g)).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c f := by
    refine Lp.ext (((d.output_mem hR (input_support hR (c • f))).coeFn_toLp).trans ?_)
    rw [map_smul,map_smul]
    exact ((d.output_mem hR (input_support hR f)).coeFn_toLp.const_smul c).symm.trans
      (Lp.coeFn_smul _ _).symm

def op : domain R →L[ℂ] Scalar :=
  (d.linear hR).mkContinuous (d.cost R + d.backgroundNorm)
    fun f => d.output_bound hR (input_support hR f)

def correction : domain R →L[ℂ] Scalar :=
  d.op hR - frequency.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (d.angular.comp (domain R).subtypeL)

theorem op_ae (f : domain R) : ⇑(d.op hR f) =ᵐ[volume] d.T (input hR f) :=
  (d.output_mem hR (input_support hR f)).coeFn_toLp

theorem correction_apply (f : domain R) :
    d.correction hR f = d.op hR f - frequency.symm (d.angular f.val) := rfl

theorem correction_ae (f : domain R) :
    ⇑(d.correction hR f) =ᵐ[volume] d.T (input hR f) - inverse (d.mul (input hR f)) := by
  rw [correction_apply]
  exact (Lp.coeFn_sub _ _).trans ((d.op_ae hR f).sub (inverse_spec (d.mul (input hR f))).2)

theorem correction_norm : ‖d.correction hR‖ ≤ d.cost R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (d.cost_nonneg hR) fun f => ?_
  have he := Lp.ext ((d.correction_ae hR f).trans
    (d.difference_mem hR (input_support hR f)).coeFn_toLp.symm)
  rw [he]
  exact d.difference_bound hR (input_support hR f)

theorem op_norm : ‖d.op hR‖ ≤ d.cost R + d.backgroundNorm :=
  ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (d.cost_nonneg hR) d.background_nonneg)
    fun f => d.output_bound hR (input_support hR f)

end Data
end Curvature.Initial.CompactDefect
