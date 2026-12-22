import Curvature.Optical.Massive.Multiplier.Measurable
import Curvature.Sharp.SquareSum

/-!
# Off-diagonal decay for the differentiated inverse

The two estimates at orders ±1/2 give the summable half-order
kernel on all Fourier blocks, including the lowest one. No regularity
of an unlocalized pivot input is assumed. The strong reconstruction
on that pivot is applied before taking extended norms.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Besov

open Sharp (X Cutoff hSize scale project)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {C s : ℝ} (χ : Cutoff)

/-- Uniform Fourier estimates from the two half-order bounds in the slice theorem. -/
def Half (A : L2Class 2 E →L[ℂ] L2Class 2 F) (C : ℝ) : Prop :=
  ∀ a : ℝ, a = 1/2 ∨ a = -(1/2) → ∀ u : L2Class 2 E,
    hSize a (𝓕 u : L2Class 2 E) < ⊤ →
    hSize a (𝓕 (A u) : L2Class 2 F) ≤ ENNReal.ofReal C * hSize a (𝓕 u : L2Class 2 E)

def loss (C : ℝ) := (14:ℝ)^(1/2:ℝ) * C * (2:ℝ)^(5/2:ℝ)
def cost (C : ℝ) := loss C * (3+2*√2)
def kernel (C : ℝ) (k j : ℕ) :=
  ENNReal.ofReal (loss C) * ENNReal.ofReal ((2:ℝ)^(-|(k:ℝ)-(j:ℝ)|/2))

theorem loss_nonneg (hC : 0 ≤ C) : 0 ≤ loss C := by unfold loss; positivity

theorem cost_ge (hC : 0 ≤ C) : C ≤ cost C := by
  refine le_trans (b := loss C) ?_ (le_mul_of_one_le_right (loss_nonneg hC)
    (by linarith [Real.sqrt_nonneg 2]))
  exact (le_mul_of_one_le_left hC (Real.one_le_rpow (by norm_num) (by norm_num))).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) (by norm_num)))

theorem column (hC : 0 ≤ C) (j : ℕ) :
    (∑' k, kernel C k j) ≤ ENNReal.ofReal (cost C) := by
  rw [cost,ENNReal.ofReal_mul (loss_nonneg hC)]
  simp only [kernel,ENNReal.tsum_mul_left]
  exact mul_le_mul_right (half_column j) _

private theorem scale_ident (k j : ℕ) {a : ℝ}
    (ha : ((k:ℝ)-j)*a = |(k:ℝ)-j|/2) :
    scale j ^ a = scale k ^ a * (2:ℝ)^(-|(k:ℝ)-j|/2) := by
  simp only [scale,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact congrArg ((2:ℝ) ^ ·) (by linarith only [ha] : (j:ℝ)*a = (k:ℝ)*a + -|(k:ℝ)-j|/2)

private theorem choose_order (k j : ℕ) :
    ∃ a : ℝ, (a = 1/2 ∨ a = -(1/2)) ∧ ((k:ℝ)-j)*a = |(k:ℝ)-j|/2 := by
  rcases le_total (j:ℝ) k with h|h
  · exact ⟨1/2,Or.inl rfl,by rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring⟩
  exact ⟨-(1/2),Or.inr rfl,by rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring⟩

variable {A : L2Class 2 E →L[ℂ] L2Class 2 F}

theorem diagonal (hC : 0 ≤ C) (hA : Half A C) (u : L2Class 2 E) (k j : ℕ) :
    ‖project χ k (A (project χ j u))‖ₑ ≤ kernel C k j * ‖project χ j u‖ₑ := by
  obtain ⟨a,ha,hs⟩ := choose_order k j
  have he : |a| = 1/2 := by rcases ha with rfl|rfl <;> norm_num
  have hw := Sharp.project_localized χ j u
  have hm := hA a ha _ (Sharp.localized_finite a hw)
  have hc := (Sharp.project_estimate χ a k (A (project χ j u))).trans
    (mul_le_mul_right (hm.trans (mul_le_mul_right (Sharp.localized_estimate a hw) _)) _)
  have hk := Real.rpow_pos_of_pos (Sharp.scale_pos k) a
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top).mp
  refine hc.trans_eq ?_
  rw [he,show (((1:ℕ):ℝ)+4)*(1/2) = 5/2 by norm_num,scale_ident k j hs,kernel,loss]
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^(5/2:ℝ)),ENNReal.ofReal_mul hk.le,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (14:ℝ)^(1/2:ℝ)*C),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (14:ℝ)^(1/2:ℝ))]
  ac_rfl

theorem row (hC : 0 ≤ C) (hA : Half A C) (u : L2Class 2 E) (k : ℕ) :
    ‖project χ k (A u)‖ₑ ≤ ∑' j, kernel C k j * ‖project χ j u‖ₑ :=
  ((project χ k).hasSum (A.hasSum (Sharp.project_hasSum χ u))).enorm_le_of_bounded
    ENNReal.summable.hasSum (diagonal χ hC hA u k)

theorem family {R : Time s → L2Class 2 E →L[ℂ] L2Class 2 F} (hC : 0 ≤ C)
    (hR : ∀ t, Half (R t) C) {u : Time s → L2Class 2 E}
    (hu : StronglyMeasurable[completed s] u) :
    complexX χ .two (fun t => R t (u t)) ≤ ENNReal.ofReal (cost C) * complexX χ .two u := by
  refine columns .two (column hC)
    (fun j => ((project χ j).continuous.comp_stronglyMeasurable hu).enorm) fun k => ?_
  exact Eventually.of_forall fun t => row χ hC (hR t) (u t) k

end Curvature.Optical.Massive.Besov
