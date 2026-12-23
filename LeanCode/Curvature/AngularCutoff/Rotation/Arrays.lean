import Curvature.Angular.Sphere
import Curvature.Sobolev.Homogeneous
import Curvature.Sobolev.Morrey

/-!
# Cartesian arrays on `ℝ³`

Norms for Lemma `st:a16-alignment:rotation`. All arrays are measured with
Lebesgue measure and square sums over their components, including the
derivative indices. An array with `L²` bounds for itself and for its first
derivatives has an `L⁶` bound for each component, and a pointwise bound of a
gradient by finitely many such components controls the oscillation.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.AngularCutoff.Rotation

open Angular (Space)
open Sobolev (Domain axis classicalGradient classicalGradient_continuous S₃
  hasWeakDeriv_of_contDiffOn)

variable {ι : Type*} [Fintype ι] {F : ι → Space → ℝ} {c : ℝ}

/-- The `L²` size of an array with its square sum length. -/
def arrayL2 (F : ι → Space → ℝ) : ℝ≥0∞ := eLpNorm (fun x => √(∑ I, F I x ^ 2)) 2 volume

/-- The array of all Cartesian derivatives, with the derivative index first. -/
def arrayD {ι : Type*} (F : ι → Space → ℝ) (I : Fin 3 × ι) (x : Space) : ℝ :=
  fderiv ℝ (F I.2) x (axis I.1)

theorem component_le (F : ι → Space → ℝ) (I : ι) : eLpNorm (F I) 2 volume ≤ arrayL2 F := by
  refine eLpNorm_mono_real fun x => ?_
  exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun J => F J x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ I))

theorem gradient_le (F : ι → Space → ℝ) (I : ι) :
    eLpNorm (classicalGradient (F I)) 2 volume ≤ arrayL2 (arrayD F) := by
  refine eLpNorm_mono_real fun x => ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun k _ => ?_
  change ‖fderiv ℝ (F I) x (axis k)‖ ^ 2 ≤ _
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun J => arrayD F (k,J) x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ I)

theorem S₃_nonneg : 0 ≤ S₃ := by unfold Sobolev.S₃; positivity

/-- The `L⁶` bound of a component from the first derivatives. -/
theorem component_six (hF : ∀ I, ContDiff ℝ 1 (F I)) (h₀ : arrayL2 F < ⊤)
    (h₁ : arrayL2 (arrayD F) ≤ ENNReal.ofReal c) (I : ι) :
    eLpNorm (F I) 6 volume ≤ ENNReal.ofReal (S₃ * c) := by
  have hm : MemLp (F I) 2 := ⟨(hF I).continuous.aestronglyMeasurable,(component_le F I).trans_lt h₀⟩
  have hd (j : Fin 3) : MemLp (fun x => classicalGradient (F I) x j) 2 := by
    refine ⟨(((hF I).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).aestronglyMeasurable,lt_of_le_of_lt ?_ (h₁.trans_lt ENNReal.ofReal_lt_top)⟩
    exact (eLpNorm_mono fun x => PiLp.norm_apply_le (classicalGradient (F I) x) j).trans
      (gradient_le F I)
  have h := (Sobolev.Homogeneous.h1_l6 ℝ (G := classicalGradient (F I)) hm
    (fun j => hasWeakDeriv_of_contDiffOn (hF I).contDiffOn (axis j)) hd).2.1
  refine h.trans ?_
  rw [ENNReal.ofReal_mul S₃_nonneg]
  exact mul_le_mul_right ((gradient_le F I).trans h₁) _

/-- A field dominated by a finite sum of scalar functions. -/
theorem sum_bound {V : Type*} [NormedAddCommGroup V] {G : Space → V} {b : ℝ} {p B : ℝ≥0∞}
    (hp : 1 ≤ p) (hF : ∀ I, Continuous (F I)) (hG : ∀ x, ‖G x‖ ≤ b * ∑ I, |F I x|)
    (hB : ∀ I, eLpNorm (F I) p volume ≤ B) :
    eLpNorm G p volume ≤ ENNReal.ofReal b * (Fintype.card ι * B) := by
  by_cases hb : 0 ≤ b
  · have h : eLpNorm G p volume ≤ eLpNorm (b • ∑ I, fun x => ‖F I x‖) p volume := by
      refine eLpNorm_mono_real fun x => (hG x).trans_eq ?_
      simp only [Pi.smul_apply,Finset.sum_apply,Real.norm_eq_abs,smul_eq_mul]
    refine h.trans ?_
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg hb]
    refine mul_le_mul_right ((eLpNorm_sum_le
      (fun I _ => (hF I).norm.aestronglyMeasurable) hp).trans ?_) _
    refine (Finset.sum_le_card_nsmul _ _ B fun I _ => ?_).trans_eq ?_
    · rw [eLpNorm_norm]
      exact hB I
    · rw [nsmul_eq_mul,Finset.card_univ]
  · have h : eLpNorm G p volume ≤ eLpNorm (fun _ : Space => (0:ℝ)) p volume := by
      refine eLpNorm_mono_real fun x => (hG x).trans ?_
      exact mul_nonpos_of_nonpos_of_nonneg (not_le.mp hb).le
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact (h.trans_eq (eLpNorm_zero (p := p) (μ := volume))).trans zero_le

/-- A smooth map whose gradient is dominated by the components of an array has small oscillation,
if the array and its first derivatives are small in `L²`. -/
theorem oscillation_bound {u : Space → Space} (hu : ContDiff ℝ 1 u) {b δ : ℝ} (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (hF : ∀ I, ContDiff ℝ 1 (F I))
    (hG : ∀ x, ‖classicalGradient u x‖ ≤ b * ∑ I, |F I x|)
    (h₂ : ∀ I, eLpNorm (F I) 2 volume ≤ ENNReal.ofReal δ)
    (h₆ : ∀ I, eLpNorm (F I) 6 volume ≤ ENNReal.ofReal (S₃ * δ)) (x y : Space) :
    ‖u x - u y‖ ≤ Sobolev.Morrey.oscillationConstant * (b * Fintype.card ι * (1 + S₃)) * δ := by
  have hc := Sobolev.Morrey.oscillationConstant_nonneg
  have hs := S₃_nonneg
  have h := Sobolev.Morrey.smooth_oscillation hu x y
  have e₂ := sum_bound (by norm_num) (fun I => (hF I).continuous) hG h₂
  have e₆ := sum_bound (by norm_num) (fun I => (hF I).continuous) hG h₆
  have hh := h.trans (mul_le_mul_right (add_le_add e₂ e₆) _)
  rw [← mul_add,← mul_add,← ENNReal.ofReal_add hδ (mul_nonneg hs hδ),
    show (Fintype.card ι : ℝ≥0∞) = ENNReal.ofReal (Fintype.card ι) by simp,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul hc,
    ← ofReal_norm] at hh
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh).trans_eq ?_
  ring

end Curvature.AngularCutoff.Rotation
