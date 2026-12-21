import Curvature.Fourier.HyperplaneTrace
import Curvature.Fourier.GraphTrace.Shear

/-!
# Order-one traces on Borel graphs

Theorem 4.45 (`st:fourier:graph-trace`). The order-one models are
`HyperplaneTrace.complexModel` and `HyperplaneTrace.realModel`.
The same Borel version realizes every graph trace for fixed data.
Smooth Lipschitz flattening commutes with the flat half-order trace
after passing to the physical L² class.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real ContDiff Topology Distributions BoundedContinuousFunction
noncomputable section

namespace Curvature.Fourier.GraphTrace
open Sobolev (L2Class Domain Hs)
open HyperplaneTrace (Test Model time complexModel realModel)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section General
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {𝕜 X : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Model 𝕜 (1+d) E X) [CompleteSpace E]
    {σ : Domain d → ℝ} (hσ : Measurable σ)

theorem graph (u : X) :
    ‖trace M hσ u‖^2 ≤ ‖M.read u‖ * ‖dt M u‖ ∧
    ‖M.read u‖ * ‖dt M u‖ ≤ 1/2 * ‖u‖^2 ∧
    ‖trace M hσ‖ ≤ (2:ℝ)^(-(1/2:ℝ)) ∧
    Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis (time d)] (M.read u) (dt M u) :=
  ⟨(trace_product M hσ u).1,(trace_product M hσ u).2,
    (trace_norm M hσ).trans_eq HyperplaneTrace.constant_eq,dt_weak M u⟩

theorem simultaneous [MeasurableSpace E] [BorelSpace E] (u : X) :
    ∃ V : ℝ × Domain d → E, Measurable V ∧ Represents M u V ∧
      (∀ σ : Domain d → ℝ, ∀ h : Measurable σ,
        ⇑(trace M h u) =ᵐ[volume] fun y => V (σ y,y)) ∧
      ∀ W, Represents M u W → ∀ᵐ y ∂volume, ∀ t, V (t,y) = W (t,y) :=
  ⟨version M u,(version_measurable M u).measurable,represents M u,
    fun _ h => trace_ae M h u,fun _ => unique_lines M (represents M u)⟩

theorem planar (M : Model 𝕜 (1+2) E X) {σ : Domain 2 → ℝ} (hs : Measurable σ)
    (u : X) :
    MemLp ⇑(trace M hs u) 4 volume ∧
      (eLpNorm ⇑(trace M hs u) 4 volume).toReal ≤ fourCost * ‖u‖ := by
  have hh := trace_four M hs u
  have he : ENNReal.ofReal fourCost * ‖u‖ₑ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top
  refine ⟨⟨(Lp.memLp _).1,hh.trans_lt he⟩,?_⟩
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal fourCost_pos.le,toReal_enorm]
    using ENNReal.toReal_mono he.ne hh

end General

variable {σ : Domain 2 → ℝ} {L : ℝ≥0} (hs : ContDiff ℝ ∞ σ) (hl : LipschitzWith L σ)

section Flatten
variable {𝕜 V X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

include hl in
theorem half_bound (M : Model 𝕜 (1+2) V X) (A : X →L[𝕜] Y)
    (ha : ‖A‖ ≤ HyperplaneTrace.constant) :
    ‖A.comp (pull M hs)‖ ≤ (2:ℝ)^(-(1/2:ℝ)) * (1+(L:ℝ)) := by
  rw [← HyperplaneTrace.constant_eq]
  exact (A.opNorm_comp_le (pull M hs)).trans
    (mul_le_mul ha (pull_bound M hs hl) (norm_nonneg _) HyperplaneTrace.constant_nonneg)

end Flatten

section Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E]
attribute [local instance 50] InnerProductSpace.complexToReal

def complexHalf (hs : ContDiff ℝ ∞ σ) : Hs 1 (1+2) E →L[ℂ] Hs (1/2) 2 E :=
  HyperplaneTrace.complex.comp (pull (complexModel (1+2) E) hs)

include hl

theorem complex_flat :
    (Hs.physical (by norm_num)).comp (complexHalf (E := E) hs) =
      trace (complexModel (1+2) E) hs.continuous.measurable := by
  apply unique
  intro φ
  rw [ContinuousLinearMap.comp_apply,complexHalf,ContinuousLinearMap.comp_apply,pull_core _ hs hl]
  refine (HyperplaneTrace.complex_ae (pullTest ℂ hs φ)).trans (.of_forall fun y => ?_)
  change φ (shear σ (prependTime 2 (0,y))) = _
  rw [shear_apply,zero_add]

theorem complex_half :
    ‖(HyperplaneTrace.complex (d := 2) (E := E)).comp (pull (complexModel (1+2) E) hs)‖ ≤
      (2:ℝ)^(-(1/2:ℝ)) * (1+(L:ℝ)) :=
  half_bound hs hl (complexModel (1+2) E) HyperplaneTrace.complex HyperplaneTrace.complex_norm

end Complex

section Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
local instance complete : CompleteSpace E := FiniteDimensional.complete ℝ E

def realHalf (hs : ContDiff ℝ ∞ σ) :
    Hs.realSpace 1 (1+2) E →L[ℝ] Hs.realSpace (1/2) 2 E :=
  HyperplaneTrace.real.comp (pull (realModel (1+2) E) hs)

include hl

theorem real_flat :
    (Hs.realPhysical (by norm_num)).comp (realHalf (E := E) hs) =
      trace (realModel (1+2) E) hs.continuous.measurable := by
  apply unique
  intro φ
  rw [ContinuousLinearMap.comp_apply,realHalf,ContinuousLinearMap.comp_apply,pull_core _ hs hl]
  refine (HyperplaneTrace.real_ae (pullTest ℝ hs φ)).trans (.of_forall fun y => ?_)
  change φ (shear σ (prependTime 2 (0,y))) = _
  rw [shear_apply,zero_add]

theorem real_half :
    ‖(HyperplaneTrace.real (d := 2) (E := E)).comp (pull (realModel (1+2) E) hs)‖ ≤
      (2:ℝ)^(-(1/2:ℝ)) * (1+(L:ℝ)) :=
  half_bound hs hl (realModel (1+2) E) HyperplaneTrace.real HyperplaneTrace.real_norm

end Real
end Curvature.Fourier.GraphTrace
