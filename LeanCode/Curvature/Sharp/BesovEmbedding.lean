import Curvature.Sharp.ProductEnvelope
import Curvature.Sharp.SquareSum.Integral
import Mathlib.Analysis.MeanInequalities

/-!
# The planar Besov embedding and quadratic product

Lemma `st:a16-optical-cap:besov`. Cauchy–Schwarz on the block index gives the embedding
of every positive order. The product of two functions of order one half is square
integrable, and its blocks in the L¹ and L² realizations agree.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Sharp.BesovEmbedding

open Sobolev (L2Class Hs)
open ProductEnvelope (cost half nonneg multiply multiply_ae rmultiply rmultiply_ae RealH RealPlane)

variable (C : Cutoff) {r : ℝ}

def embedding (r : ℝ) : ℝ := √(1 - (2:ℝ) ^ (-(2*r)))⁻¹ * (14:ℝ) ^ r

theorem ratio (hr : 0 < r) : (2:ℝ) ^ (-(2*r)) ∈ Ioo (0:ℝ) 1 :=
  ⟨by positivity,Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)⟩

theorem embedding_pos (hr : 0 < r) : 0 < embedding r := by
  have h := ratio hr
  have : 0 < (1 - (2:ℝ) ^ (-(2*r)))⁻¹ := inv_pos.mpr (sub_pos.mpr h.2)
  unfold embedding
  positivity

theorem geometric (hr : 0 < r) : ∑' j, ENNReal.ofReal (scale j ^ (-r)) ^ (2:ℝ) =
    ENNReal.ofReal (1 - (2:ℝ) ^ (-(2*r)))⁻¹ := by
  have h := ratio hr
  have he (j : ℕ) : ENNReal.ofReal (scale j ^ (-r)) ^ (2:ℝ) =
      ENNReal.ofReal (((2:ℝ) ^ (-(2*r))) ^ j) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (scale_pos j).le _) zero_le_two,scale,
      ← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul zero_le_two,← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two]
    congr 2
    ring
  simp only [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg h.1.le j)
    (summable_geometric_of_lt_one h.1.le h.2),tsum_geometric_of_lt_one h.1.le h.2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The embedding of every positive order. -/
theorem embed (hr : 0 < r) (h : H r E) :
    spatialBesov C h ≤ ENNReal.ofReal (embedding r) * ‖h‖ₑ := by
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℕ)
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (f := fun j => ENNReal.ofReal (scale j ^ (-r)))
    (g := fun j => ENNReal.ofReal (scale j ^ r) * ‖block C j h‖ₑ)
    measurable_from_nat.aemeasurable measurable_from_nat.aemeasurable
  simp only [lintegral_count,Pi.mul_apply] at hc
  have h₁ (j : ℕ) : ENNReal.ofReal (scale j ^ (-r)) * (ENNReal.ofReal (scale j ^ r) * ‖block C j h‖ₑ) =
      ‖block C j h‖ₑ := by
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg (scale_pos j).le _),
      ← Real.rpow_add (scale_pos j),neg_add_cancel,Real.rpow_zero,ENNReal.ofReal_one,one_mul]
  have h₂ : ∑' j, (ENNReal.ofReal (scale j ^ r) * ‖block C j h‖ₑ) ^ (2:ℝ) = squareSum C r h := by
    refine tsum_congr fun j => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,ENNReal.rpow_two (‖block C j h‖ₑ),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (scale_pos j).le _) zero_le_two,
      ← Real.rpow_mul (scale_pos j).le,mul_comm r]
  have h₃ : squareSum C r h ^ (1/2:ℝ) ≤ ENNReal.ofReal ((14:ℝ) ^ r) * ‖h‖ₑ := by
    refine (ENNReal.rpow_le_rpow (square_sum_order C r h).2 (by norm_num)).trans (le_of_eq ?_)
    rw [abs_of_pos hr,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.rpow_mul (by norm_num),
      ← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
    ring_nf
  simp only [h₁,h₂,geometric hr] at hc
  refine hc.trans ((mul_le_mul_right h₃ _).trans (le_of_eq ?_))
  rw [embedding,ENNReal.ofReal_mul (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (ratio hr).2.le)) (by norm_num),
    mul_assoc]

/-- The same bound on the real subspace. -/
theorem real_embed {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hr : 0 < r) (h : Hs.realSpace r 2 F) :
    realSpatialBesov C h ≤ ENNReal.ofReal (embedding r) * ‖h‖ₑ := embed C hr h.val

/-- The product of two complex functions of order one half. -/
theorem product (f g : H (1/2) ℂ) : ∃ z : L2Class 2 ℂ,
    ⇑z =ᵐ[volume] (fun x => Hs.physical (nonneg half) f x * Hs.physical (nonneg half) g x) ∧
      spatialBesov C (l2 ℂ z) ≤ ENNReal.ofReal cost * ‖f‖ₑ * ‖g‖ₑ := by
  obtain ⟨z,hz,-⟩ := ProductEnvelope.product C half half (r := 0) (by norm_num) f g
  refine ⟨Hs.physical le_rfl z,hz,?_⟩
  rw [← l1_eq_l2 ((multiply_ae _ _).trans hz.symm)]
  exact ProductEnvelope.besov C f g

/-- The product of two real functions of order one half. -/
theorem real_product (f g : RealH (1/2)) : ∃ z : RealPlane,
    ⇑z =ᵐ[volume] (fun x => Hs.realPhysical (nonneg half) f x * Hs.realPhysical (nonneg half) g x) ∧
      realSpatialBesov C (realL2 ℝ z) ≤ ENNReal.ofReal cost * ‖f‖ₑ * ‖g‖ₑ := by
  obtain ⟨z,hz,-⟩ := ProductEnvelope.real_product C half half (r := 0) (by norm_num) f g
  refine ⟨Hs.realPhysical le_rfl z,hz,?_⟩
  have he : realL1 ℝ (rmultiply (Hs.realPhysical (nonneg half) f) (Hs.realPhysical (nonneg half) g)) =
      realL2 ℝ (Hs.realPhysical le_rfl z) := by
    apply Subtype.ext
    exact l1_eq_l2 ((embedL1_ae _).trans ((((rmultiply_ae _ _).trans hz.symm).fun_comp
      Sobolev.Complexified.embed).trans (Sobolev.embedL2_ae _).symm))
  rw [← he]
  exact ProductEnvelope.real_besov C f g

end Curvature.Sharp.BesovEmbedding
