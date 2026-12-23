import Curvature.Optical.Lapse.Background
import Curvature.Optical.ShortNull.Half.Flat
import Curvature.Sharp.Sobolev.Real
import Curvature.Sobolev.CoordinateSobolev

/-!
# Critical Euclidean embeddings used for cut traces

Lemma `st:fm145-1:critical-embeddings`. The coordinate inequality for the square of a compactly
supported real function and Hölder's inequality at 3 and 3/2 give the first embedding with the
constant 2. The second one is the planar embedding of the half order space at exponent four.
The two structures record a positive constant with the corresponding property, so that later
estimates can be stated for every admissible choice.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Section.Critical
open Heat.Plane (X)
open ShortNull (complexify flatHalf)
open Sobolev (Domain Hs axis classicalGradient)
open Sharp.PlaneSobolev (half_range)

/-- A positive constant with `‖G‖₃ ≤ S ‖DG‖_{3/2}` for every compactly supported real `C¹`
function on Euclidean three-space. -/
structure GradientConstant (S : ℝ) : Prop where
  pos : 0 < S
  bound : ∀ G : Domain 3 → ℝ, ContDiff ℝ 1 G → HasCompactSupport G →
    eLpNorm G 3 volume ≤ ENNReal.ofReal S * eLpNorm (classicalGradient G) (3/2) volume

/-- A positive constant with `‖h‖₄ ≤ S ‖h‖_{H^{1/2}}` for every real function representing an
element of the half order space of the Euclidean plane. -/
structure HalfConstant (S : ℝ) : Prop where
  pos : 0 < S
  bound : ∀ h : X → ℝ, flatHalf h < ⊤ → eLpNorm h 4 volume ≤ ENNReal.ofReal S * flatHalf h

private theorem square_norm (G : Domain 3 → ℝ) :
    eLpNorm (fun x => G x ^ 2) (3/2) volume = eLpNorm G 3 volume ^ 2 := by
  have h := eLpNorm_norm_rpow (p := 3/2) (μ := (volume : Measure (Domain 3))) G (q := 2) two_pos
  rw [show (3/2 : ℝ≥0∞) * ENNReal.ofReal 2 = 3 by
    rw [ENNReal.ofReal_ofNat,ENNReal.div_mul_cancel (by norm_num) (by finiteness)],
    ENNReal.rpow_two] at h
  rw [← h]
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  rw [Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow,abs_pow,Real.norm_eq_abs,abs_abs]

private theorem square_partial {G : Domain 3 → ℝ} (hG : ContDiff ℝ 1 G) (j : Fin 3) :
    eLpNorm (fun x => fderiv ℝ (fun y => G y ^ 2) x (axis j)) 1 volume ≤
      ENNReal.ofReal 2 * (eLpNorm G 3 volume * eLpNorm (classicalGradient G) (3/2) volume) := by
  have hh := Lapse.holder (μ := (volume : Measure (Domain 3))) (p := 3) (q := 3/2) (r := 1)
    (𝕜 := ℝ) (by
      rw [ENNReal.inv_div (by simp) (by simp),inv_one,← one_div,ENNReal.div_add_div_same]
      norm_num
      exact ENNReal.div_self (by norm_num) (by finiteness))
    hG.continuous.aestronglyMeasurable
    (Sobolev.classicalGradient_continuous hG).aestronglyMeasurable
  refine le_trans ?_ (mul_le_mul_right hh _)
  rw [show ENNReal.ofReal 2 = ‖(2:ℝ)‖ₑ by rw [Real.enorm_of_nonneg two_pos.le],
    ← eLpNorm_const_smul]
  refine eLpNorm_mono fun x => ?_
  have hd : fderiv ℝ (fun y => G y ^ 2) x (axis j) = 2 * (G x * fderiv ℝ G x (axis j)) := by
    have h := ((hG.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv
    rw [h]
    simp [mul_assoc]
  rw [hd,norm_mul,norm_mul,Pi.smul_apply,norm_smul,Pi.smul_apply',norm_smul]
  gcongr
  exact PiLp.norm_apply_le (classicalGradient G x) j

/-- The first critical embedding holds with the constant 2. -/
theorem gradientConstant_two : GradientConstant 2 where
  pos := two_pos
  bound G hG hK := by
    have hs := Sobolev.coordinate_sobolev (hG.pow 2)
      (hK.comp_left (g := fun y : ℝ => y^2) (by simp))
    set a := eLpNorm G 3 volume
    set d := eLpNorm (classicalGradient G) (3/2) volume
    have hp : ∏ j : Fin 3, (eLpNorm (fun x => fderiv ℝ (fun y => G y ^ 2) x (axis j)) 1 volume) ^
        (1/3:ℝ) ≤ ENNReal.ofReal 2 * (a * d) := by
      refine (Finset.prod_le_prod' fun j _ =>
        ENNReal.rpow_le_rpow (square_partial hG j) (by norm_num)).trans_eq ?_
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num
      rfl
    have h : a ^ 2 ≤ ENNReal.ofReal 2 * (a * d) := (square_norm G).ge.trans (hs.trans hp)
    rcases eq_or_ne a 0 with h₀ | h₀
    · rw [h₀]
      exact zero_le
    have ht : a ≠ ⊤ := (hG.continuous.memLp_of_hasCompactSupport hK).2.ne
    refine (ENNReal.mul_le_mul_iff_right h₀ ht).mp ?_
    rw [← sq]
    refine h.trans_eq ?_
    ring

/-- The half norm does not change under the inclusion of the reals in the complex numbers. -/
theorem flatHalf_complexify {𝕂 : Type*} [RCLike 𝕂] (f : X → 𝕂) :
    flatHalf (complexify f) = flatHalf f := by
  rw [← ShortNull.half_eq_flatHalf ShortNull.euclideanPlane,ShortNull.half_complexify,
    ShortNull.half_eq_flatHalf]

/-- The planar embedding for either scalar field, on any representative. -/
theorem half_embedding {𝕂 : Type*} [RCLike 𝕂] {h : X → 𝕂} (hh : flatHalf h < ⊤) :
    eLpNorm h 4 volume ≤ ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2)) * flatHalf h := by
  obtain ⟨v,hv⟩ := ShortNull.flatHalf_finite.mp hh
  have h₄ := Sharp.PlaneSobolev.four v
  rw [eLpNorm_congr_ae hv,ShortNull.eLpNorm_complexify,← ShortNull.flatHalf_physical v,
    ShortNull.flatHalf_congr hv,flatHalf_complexify] at h₄
  exact h₄

/-- The constant of the second embedding. It serves both scalar fields. -/
def planarConstant : ℝ := max 1 (Sharp.PlaneSobolev.C (1/2))

theorem planarConstant_pos : 0 < planarConstant := zero_lt_one.trans_le (le_max_left _ _)

theorem halfConstant_planar : HalfConstant planarConstant where
  pos := planarConstant_pos
  bound _ hh := (half_embedding hh).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

/-- Lemma `st:fm145-1:critical-embeddings`. Both constants are absolute, and the second bound
holds for the real and for the complex space, as a statement on the classes of the half order
space and as a statement on their representatives. -/
theorem critical_embeddings : ∃ S T : ℝ, GradientConstant S ∧ HalfConstant T ∧
    (∀ h : X → ℂ, flatHalf h < ⊤ → eLpNorm h 4 volume ≤ ENNReal.ofReal T * flatHalf h) ∧
    (∀ v : Hs (1/2) 2 ℂ,
      eLpNorm ⇑(Hs.physical half_range.1.le v) 4 volume ≤ ENNReal.ofReal T * ‖v‖ₑ) ∧
    ∀ v : Hs.realSpace (1/2) 2 ℝ,
      eLpNorm ⇑(Hs.realPhysical half_range.1.le v) 4 volume ≤ ENNReal.ofReal T * ‖v‖ₑ := by
  have hT : ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2)) ≤ ENNReal.ofReal planarConstant :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  exact ⟨2,planarConstant,gradientConstant_two,halfConstant_planar,
    fun h hh => (half_embedding hh).trans (mul_le_mul_left hT _),
    fun v => (Sharp.PlaneSobolev.four v).trans (mul_le_mul_left hT _),
    fun v => (Sharp.PlaneSobolev.real_four v).trans (mul_le_mul_left hT _)⟩

end Curvature.Optical.Section.Critical
