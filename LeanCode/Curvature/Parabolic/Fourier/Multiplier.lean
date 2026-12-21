import Curvature.Parabolic.Fourier.Basic
import Curvature.Sobolev.Compatibility
import Curvature.Sobolev.Interpolation

/-!
# Scalar symbols between arbitrary Fourier orders

Use the weighted L² model for the operator. Even at negative
orders only the weighted output needs to be square integrable.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Domain L2Class Hs MultiIndex coordinateDirections directional weight Complexified)
variable {d : ℕ} {s t : ℝ} {E : Type*} [NormedAddCommGroup E]

structure Multiplier (t s : ℝ) (m : Domain d → ℂ) : Prop where
  measurable : Measurable m
  bound : ∀ ξ, ‖m ξ‖ ≤ weight ξ ^ (t-s)

namespace Multiplier
variable {m : Domain d → ℂ} (h : Multiplier t s m)
section Complex
variable [InnerProductSpace ℂ E]

theorem norm_formula (f : Hs t d E) (ξ : Domain d) :
    ‖weight ξ ^ s • m ξ • f.frequency ξ‖ =
      (weight ξ ^ s * ‖m ξ‖) * ‖f.frequency ξ‖ := by
  rw [norm_smul,norm_smul,Real.norm_of_nonneg
    (Real.rpow_pos_of_pos (Sobolev.weight_pos ξ) s).le,mul_assoc]

theorem norm_formula' (f : Hs t d E) (ξ : Domain d) :
    ‖f.stored ξ‖ =
      (weight ξ ^ s * weight ξ ^ (t-s)) * ‖f.frequency ξ‖ := by
  rw [← Real.rpow_add (Sobolev.weight_pos ξ),add_sub_cancel,← f.recover ξ,norm_smul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (Sobolev.weight_pos ξ) t).le]

def value (m : Domain d → ℂ) (f : Hs t d E) (ξ : Domain d) := m ξ • f.frequency ξ

theorem mem (h : Multiplier t s m) (f : Hs t d E) :
    MemLp (fun ξ => weight ξ ^ s • value m f ξ) 2 := by
  refine (Lp.memLp f.stored).mono (Sobolev.weighted_measurable s
    (h.measurable.aestronglyMeasurable.smul f.measurable_frequency)) ?_
  filter_upwards with ξ
  rw [value,norm_formula (m := m) (s := s),norm_formula' (s := s)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.bound ξ)
    (Real.rpow_pos_of_pos (Sobolev.weight_pos ξ) s).le) (norm_nonneg _)

def apply (f : Hs t d E) : Hs s d E := ⟨(h.mem f).toLp _⟩

theorem frequency (f : Hs t d E) :
    (h.apply f).frequency =ᵐ[volume] fun ξ => m ξ • f.frequency ξ := by
  filter_upwards [(h.mem f).coeFn_toLp] with ξ hξ
  apply smul_right_injective E (Real.rpow_pos_of_pos (Sobolev.weight_pos ξ) s).ne'
  dsimp only
  rw [Hs.recover]
  exact hξ

theorem norm_apply_le (f : Hs t d E) : ‖h.apply f‖ ≤ ‖f‖ := by
  change ‖(h.apply f).stored‖ ≤ ‖f.stored‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h.frequency f] with ξ hξ
  rw [← (h.apply f).recover ξ,hξ,norm_formula,norm_formula' (s := s)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.bound ξ)
    (Real.rpow_pos_of_pos (Sobolev.weight_pos ξ) s).le) (norm_nonneg _)

theorem norm_apply_eq (he : ∀ ξ, ‖m ξ‖ = weight ξ ^ (t-s)) (f : Hs t d E) :
    ‖h.apply f‖ = ‖f‖ := by
  change ‖(h.apply f).stored‖ = ‖f.stored‖
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
  filter_upwards [h.frequency f] with ξ hξ
  rw [← (h.apply f).recover ξ,hξ,norm_formula,norm_formula' (s := s),he]

def op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Hs t d E →L[ℂ] Hs s d E :=
  LinearMap.mkContinuous
    { toFun := h.apply
      map_add' := by
        intro u v
        apply Hs.frequency_ext
        refine (h.frequency _).trans (EventuallyEq.trans ?_
          (Hs.frequency_add (h.apply u) (h.apply v)).symm)
        filter_upwards [h.frequency u,h.frequency v,Hs.frequency_add u v] with ξ hu hv hw
        rw [hw,Pi.add_apply,Pi.add_apply,hu,hv,smul_add]
      map_smul' := by
        intro c u
        apply Hs.frequency_ext
        refine (h.frequency _).trans (EventuallyEq.trans ?_
          (Hs.frequency_smul c (h.apply u)).symm)
        filter_upwards [h.frequency u,Hs.frequency_smul c u] with ξ hu hv
        rw [hv,Pi.smul_apply,Pi.smul_apply,hu,smul_comm] }
    1 (fun x => by rw [one_mul]; exact h.norm_apply_le x)

theorem op_norm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ‖h.op E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [one_mul]; exact h.norm_apply_le f

end Complex

variable [InnerProductSpace ℝ E]

theorem real (hc : ∀ ξ, m (-ξ) = conj (m ξ)) (f : Hs.realSpace t d E) :
    h.op (Complexified E) f.val ∈ Hs.realSpace s d E := by
  apply (Hs.mem_realSpace_iff_ae _ (h.frequency f.val)).mpr
  filter_upwards [(Hs.mem_realSpace_iff_ae f.val EventuallyEq.rfl).mp f.property] with ξ hξ
  rw [Sobolev.Complexified.conjugate_smul,hc,starRingEnd_self_apply,hξ]

def realOp (hc : ∀ ξ, m (-ξ) = conj (m ξ)) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Hs.realSpace t d E →L[ℝ] Hs.realSpace s d E :=
  (((h.op (Complexified E)).restrictScalars ℝ) ∘L (Hs.realSpace t d E).subtypeL).codRestrict _
    (h.real hc)

end Multiplier
end Curvature.Parabolic
