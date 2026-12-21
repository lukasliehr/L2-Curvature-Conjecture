import Curvature.Parabolic.Fourier.Components.Lift

/-!
# Changing the value space at fixed Sobolev order

Apply the same map to each weighted Fourier coordinate and commute
it through the absolutely convergent inversion integral at every
order admitting pointwise evaluation.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Complexified Hs Domain weight weight_pos axis)
open Sobolev.Complexified (realPart embed ofPair)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace Components
variable {d : ℕ} {s : ℝ}

def complexMap (s : ℝ) (d : ℕ) (A : E →L[ℝ] F) :
    Hs s d (Complexified E) →L[ℝ] Hs s d (Complexified F) :=
  ((Hs.store s d (Complexified F)).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L
    (lift A).compLpL 2 volume ∘L
      ((Hs.store s d (Complexified E)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

theorem stored (A : E →L[ℝ] F) (u : Hs s d (Complexified E)) :
    ⇑(complexMap s d A u).stored =ᵐ[volume] fun ξ => lift A (u.stored ξ) :=
  (lift A).coeFn_compLpL u.stored

theorem frequency (A : E →L[ℝ] F) (u : Hs s d (Complexified E)) :
    (complexMap s d A u).frequency =ᵐ[volume] fun ξ => lift A (u.frequency ξ) := by
  filter_upwards [stored A u] with ξ hξ
  rw [Hs.frequency,Hs.frequency,hξ,map_smul]

theorem real (A : E →L[ℝ] F) (u : Hs.realSpace s d E) :
    complexMap s d A u.val ∈ Hs.realSpace s d F := by
  rw [Hs.mem_realSpace_iff_ae _ (frequency A u.val)]
  have he := (Hs.mem_realSpace_iff_ae _ EventuallyEq.rfl).mp u.property
  filter_upwards [he] with ξ hξ
  rw [← lift_conj,hξ]

end Components

open Components
variable {d : ℕ} {s : ℝ}

def map (s : ℝ) (d : ℕ) (A : E →L[ℝ] F) : Hs.realSpace s d E →L[ℝ] Hs.realSpace s d F :=
  ((complexMap s d A).comp (Hs.realSpace s d E).subtypeL).codRestrict _ (real A)

theorem map_frequency (A : E →L[ℝ] F) (u : Hs.realSpace s d E) :
    (map s d A u).val.frequency =ᵐ[volume] fun ξ => lift A (u.val.frequency ξ) :=
  frequency A u.val

theorem map_norm (s : ℝ) (d : ℕ) (A : E →L[ℝ] F) : ‖map s d A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  change ‖(complexMap s d A u.val).stored‖ ≤ ‖A‖ * ‖u.val.stored‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [stored A u.val] with ξ hξ
  rw [hξ]
  exact lift_bound _ _

theorem map_value (hs : (d:ℝ)/2 < s) (A : E →L[ℝ] F)
    (u : Hs.realSpace s d E) (x : Domain d) :
    Hs.realRepresentative (map s d A u) x = A (Hs.realRepresentative u x) := by
  apply embed.injective
  rw [Hs.realRepresentative_integral hs,← lift_embed A,Hs.realRepresentative_integral hs,
    ← (lift A).integral_comp_comm (Sobolev.integrable_kernel_smul (Hs.frequency_integrable hs u.val)
      (2*π) x)]
  refine integral_congr_ae ?_
  filter_upwards [map_frequency A u] with ξ hξ
  rw [hξ,lift_smul]

end Curvature.Parabolic
