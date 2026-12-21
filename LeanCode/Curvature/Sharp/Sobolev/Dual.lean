import Curvature.Sharp.Sobolev.Embedding
import Curvature.Sobolev.Compatibility
import Curvature.Measure.Holder

/-!
# The dual inclusion at conjugate exponent

For `st:sharp:sobolev`, apply the isometric order-paired duality
to the continuous functional on the positive Sobolev space.
The physical pairing is linear in its first slot.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


variable [InnerProductSpace ℂ E] [CompleteSpace E] {h : X → E}

theorem dual_estimate (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s)))
    (f : H s E) :
    let v := Hs.physical hs.1.le f
    Integrable (fun x => ⟪h x,v x⟫_ℂ) ∧
    ‖∫ x, ⟪h x,v x⟫_ℂ‖ ≤ C s * (eLpNorm h (ENNReal.ofReal (q s)) volume).toReal * ‖f‖ := by
  intro v
  letI : ENNReal.HolderConjugate (ENNReal.ofReal (p s)) (ENNReal.ofReal (q s)) :=
    (dual_exponents hs).ennrealOfReal
  obtain ⟨hm,he,_,_⟩ := holder_of_ae_le_mul
    (ENNReal.HolderTriple.inv_add_inv_eq_inv (ENNReal.ofReal (p s)) (ENNReal.ofReal (q s)) 1)
    (mem hs f) hh (hh.1.inner (𝕜 := ℂ) (mem hs f).1) zero_le_one
    (.of_forall fun x => (norm_inner_le_norm (h x) (v x)).trans_eq (by rw [one_mul,mul_comm]))
  refine ⟨memLp_one_iff_integrable.mp hm,?_⟩
  have hb : ‖∫ x, ⟪h x,v x⟫_ℂ‖ₑ ≤
      ENNReal.ofReal (C s) * ‖f‖ₑ * eLpNorm h (ENNReal.ofReal (q s)) volume := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    rw [ENNReal.ofReal_one,one_mul] at he
    exact he.trans (mul_le_mul_left (embedding hs f) _)
  have hc := C_pos hs
  have hf : ENNReal.ofReal (C s) * ‖f‖ₑ * eLpNorm h (ENNReal.ofReal (q s)) volume < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top) hh.2
  have ht := ENNReal.toReal_mono hf.ne hb
  rw [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,
    toReal_enorm,mul_right_comm] at ht
  exact ht

def integralFunctional (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s))) :
    H s E →ₗ[ℂ] ℂ where
  toFun f := ∫ x, ⟪h x,Hs.physical hs.1.le f x⟫_ℂ
  map_add' f g := by
    rw [map_add,← integral_add (dual_estimate hs hh f).1 (dual_estimate hs hh g).1]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (Hs.physical hs.1.le f) (Hs.physical hs.1.le g)] with x he
    rw [he,Pi.add_apply,inner_add_right]
  map_smul' c f := by
    rw [map_smul,RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c (Hs.physical hs.1.le f)] with x he
    rw [he,Pi.smul_apply,inner_smul_right,smul_eq_mul]

def dualFunctional (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s))) :
    StrongDual ℂ (H s E) :=
  (integralFunctional hs hh).mkContinuous
    (C s * (eLpNorm h (ENNReal.ofReal (q s)) volume).toReal) fun f => (dual_estimate hs hh f).2

def negative (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s))) : H (-s) E :=
  (Hs.duality s 2 E).symm (dualFunctional hs hh)

theorem negative_norm (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s))) :
    ‖negative hs hh‖ ≤ C s * (eLpNorm h (ENNReal.ofReal (q s)) volume).toReal := by
  rw [negative,LinearIsometryEquiv.norm_map]
  exact (dualFunctional hs hh).opNorm_le_bound
    (mul_nonneg (C_pos hs).le ENNReal.toReal_nonneg) fun f => (dual_estimate hs hh f).2

theorem negative_duality (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s)))
    (f : H s E) : Hs.duality s 2 E (negative hs hh) f =
      ∫ x, ⟪h x,Hs.physical hs.1.le f x⟫_ℂ := by
  rw [negative,LinearIsometryEquiv.apply_symm_apply]
  rfl

end Curvature.Sharp.PlaneSobolev
