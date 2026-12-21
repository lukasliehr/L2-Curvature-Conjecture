import Curvature.ScalarRegion.Sections.Volume
import Curvature.Optical.Lapse.Trace.Plane

/-!
# Trace on the plane in the second chart

Lemma 124.4 (`st:a2-regional-fill:sections`). Compare the speed of
the transverse coordinate lines using the upper bound in the second
chart and the lower bound in the first. In particular no derivative
of the metric or of the chart transition enters the constant.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.ScalarRegion.Sections
open Harmonic (X)
open Sobolev (classicalGradient)
open SpatialCap (Comparable)
open Bel.Phase (Plane split)
open Curvature.Optical.Lapse (parameter area plane_four)

local notation "S" => 𝓘(ℝ,X)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {G : X → Chart.Form X} {v : X → E}
    {Λ : ℝ} (y : X ≃ₘ^∞⟮S,S⟯ X)

theorem speed (hΛ : 1 ≤ Λ) (hc : ∀ x, Comparable Λ (G x))
    (hy : ∀ u, Comparable Λ (pullForm (fderiv ℝ y.symm u) (G (y.symm u)))) (x : X) :
    ‖fderiv ℝ y.symm x (split (1,0))‖ ≤ Λ := by
  have hp := zero_lt_one.trans_le hΛ
  have he : ‖split (1,0)‖ = 1 := by
    have hh : split (1,0) = Sobolev.axis (0 : Fin 3) := by
      ext i
      cases i using Fin.cases <;> simp [split,Bel.LevelCoordinate.insert,Sobolev.axis]
    rw [hh,Sobolev.norm_axis]
  have h := (hc (y.symm x) (fderiv ℝ y.symm x (split (1,0)))).1.trans (hy x (split (1,0))).2
  rw [he,one_pow,mul_one,inv_mul_le_iff₀ hp,← sq] at h
  exact le_of_sq_le_sq h hp.le

def tracePower (Λ : ℝ) :=
  4 * Λ ^ 3 * (interiorConstant Λ) ^ 3 * (√Λ * Λ^(3/2:ℝ))

def traceConstant (Λ : ℝ) := tracePower Λ ^ ((4:ℝ)⁻¹)

theorem tracePower_pos (hΛ : 1 ≤ Λ) : 0 < tracePower Λ := by
  have hp := zero_lt_one.trans_le hΛ
  have hs := sobolev_pos
  unfold tracePower interiorConstant
  positivity

omit [FiniteDimensional ℝ E] in
theorem trace (hΛ : 1 ≤ Λ) (hs : ∀ x u w, G x u w = G x w u)
    (hc : ∀ x, Comparable Λ (G x))
    (hy : ∀ u, Comparable Λ (pullForm (fderiv ℝ y.symm u) (G (y.symm u))))
    (hv : ContDiff ℝ 1 v) (hk : HasCompactSupport v) (v₀ : ℝ) :
    eLpNorm v 4 (area y G v₀) ≤
      ENNReal.ofReal (traceConstant Λ) * eLpNorm (classicalGradient v) 2 volume := by
  let D (x : X) := √Λ * ‖classicalGradient v x‖
  let N := eLpNorm (classicalGradient v) 2 volume
  have hm : Continuous D := continuous_const.mul (Sobolev.classicalGradient_continuous hv).norm
  have hp := zero_lt_one.trans_le hΛ
  have hx (s : ℝ) (w : Plane) :
      ‖fderiv ℝ v (parameter y s w)
        (fderiv ℝ y.symm (split (s,w)) (split (1,0)))‖ ≤ √Λ * D (parameter y s w) := by
    refine (Extension.Ball.Density.norm_apply_le_first _ _).trans ?_
    change ‖classicalGradient v (parameter y s w)‖ * _ ≤ _
    unfold D
    rw [← mul_assoc,Real.mul_self_sqrt hp.le,mul_comm Λ]
    exact mul_le_mul_of_nonneg_left (speed y hΛ hc hy _) (norm_nonneg _)
  have h6 : eLpNorm v 6 (MetricNorm.measure G) ≤ ENNReal.ofReal (interiorConstant Λ) * N := by
    have hb := compact_norms hΛ MeasurableSet.univ (fun x _ => hs x)
      (fun x _ => hc x) hv hk
    rw [Measure.restrict_univ] at hb
    exact le_self_add.trans hb
  have hD : eLpNorm D 2 (MetricNorm.measure G) ≤ ENNReal.ofReal (√Λ * Λ^(3/2:ℝ)) * N := by
    have hd := lp_le MeasurableSet.univ hΛ (fun x _ => hs x) (fun x _ => hc x)
      (classicalGradient v) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    rw [Measure.restrict_univ] at hd
    change eLpNorm (√Λ • (fun x => ‖classicalGradient v x‖)) 2 (MetricNorm.measure G) ≤ _
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (Real.sqrt_nonneg _),eLpNorm_norm,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc]
    exact mul_le_mul_right hd _
  have hi := h6.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (Sobolev.classicalGradient_memLp hv hk 2).eLpNorm_lt_top)
  have hh := plane_four y hΛ hs hc hy hv hi hm.measurable hx v₀
  have heq : eLpNorm v 4 (area y G v₀) ^ 4 = ∫⁻ x, ‖v x‖ₑ ^ 4 ∂area y G v₀ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := area y G v₀) (p := 4) (by norm_num)
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < (↑(4:ℕ) : ℝ)),ENNReal.rpow_natCast,
    ENNReal.rpow_natCast,heq,mul_pow,← ENNReal.ofReal_pow (by
      unfold traceConstant; exact Real.rpow_nonneg (tracePower_pos hΛ).le _)]
  have he₄ : traceConstant Λ ^ 4 = tracePower Λ := by
    simpa only [traceConstant,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (tracePower_pos hΛ).le (by decide : (4:ℕ) ≠ 0)
  rw [he₄]
  refine hh.trans ((mul_le_mul' (mul_le_mul_right (pow_le_pow_left' h6 3) _) hD).trans_eq ?_)
  have h₀ : 0 < interiorConstant Λ := mul_pos (by positivity) sobolev_pos
  rw [tracePower,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow hp.le,
    ENNReal.ofReal_pow h₀.le,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  unfold N
  ring

end Curvature.ScalarRegion.Sections
