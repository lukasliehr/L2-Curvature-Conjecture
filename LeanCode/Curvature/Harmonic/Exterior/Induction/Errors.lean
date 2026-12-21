import Curvature.Harmonic.Exterior.Induction.Products

/-!
# Summing the error terms on the end

Use the fixed list of products to define a uniform real constant.
The source is required to be measurable only on the exterior, so
apply the triangle inequality after restricting the weighted terms.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Induction

open Calculus.ProductDerivative (Component Factor Field Word ordered)
open Weighted (exterior vol)

variable {G J : Field} {n : ℕ} {r B H D : ℝ} {θ v : X → ℝ} {L : List (List Factor)}

def errorCost (B D : ℝ) : List (List Factor) → ℝ
  | [] => D
  | l::L => D * (absorptionConstant * B ^ l.length) + errorCost B D L

theorem errorCost_nonneg (hB : 1 ≤ B) (hD : 0 ≤ D) (L : List (List Factor)) :
    0 ≤ errorCost B D L := by
  have hc := absorptionConstant_ge
  induction L with
  | nil => exact hD
  | cons l L ih =>
    rw [errorCost]
    positivity

private theorem abs_factor (μ : Measure X) (f θ : X → ℝ) :
    eLpNorm (θ * fun x => |f x|) 2 μ = eLpNorm (θ * f) 2 μ := by
  apply eLpNorm_congr_norm_ae
  filter_upwards with x
  simp only [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_abs]

private theorem errors_cons (G J : Field) (l : List Factor) (L : List (List Factor))
    (D : ℝ) (v θ : X → ℝ) :
    θ * errors G J (l::L) D v =
      D • (θ * (fun x => |product G J l x|)) + θ * errors G J L D v := by
  funext x
  simp only [Pi.mul_apply,errors,List.map_cons,List.sum_cons,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  ring

theorem Lower.cut_errors (h : Lower G J n r B) (hθ : Cutoff r θ) (hH : 0 ≤ H)
    (hh : Highest G J n θ H) (hn : 2 ≤ n) (hd : 0 ≤ D)
    (hL : ∀ l ∈ L, (l.map Factor.degree).sum = n+1 ∧ 2 ≤ l.length)
    (hv : MemLp v 2 (vol (exterior r))) (hD : eLpNorm v 2 (vol (exterior r)) ≤ ENNReal.ofReal D) :
    eLpNorm (θ * errors G J L D v) 2 volume ≤
      ENNReal.ofReal (errorCost B D L * Real.sqrt (1 + H)) := by
  let μ := vol (exterior (r+1))
  have hB := h.one
  have hc := absorptionConstant_ge
  have hμ : μ ≤ vol (exterior r) := Measure.restrict_mono (smaller (by linarith)) le_rfl
  have hm : AEStronglyMeasurable θ μ := hθ.smooth.continuous.aestronglyMeasurable
  rw [cutoff_restrict hθ]
  suffices hh' : AEStronglyMeasurable (θ * errors G J L D v) μ ∧
      eLpNorm (θ * errors G J L D v) 2 μ ≤
        ENNReal.ofReal (errorCost B D L * Real.sqrt (1 + H)) from hh'.2
  induction L with
  | nil =>
    have he : errors G J [] D v = fun x => |v x| := by funext x; simp [errors]
    rw [he,errorCost,abs_factor]
    refine ⟨hm.mul (hv.1.mono_measure hμ).norm,?_⟩
    rw [show μ = vol (exterior (r+1)) from rfl,← cutoff_restrict hθ]
    exact (cutoff_bound hθ _ _).trans ((eLpNorm_mono_measure _ hμ).trans
      (hD.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hd
        (Real.one_le_sqrt.mpr (by linarith))))))
  | cons l L ih =>
    obtain ⟨h₁,h₂⟩ := hL l (List.mem_cons_self ..)
    obtain ⟨ha,hb⟩ := ih fun _ hl => hL _ (List.mem_cons_of_mem _ hl)
    have hprod := h.cut_product hθ hH hh hn h₁ h₂
    have hq : AEStronglyMeasurable (D • (θ * fun x => |product G J l x|)) μ :=
      (hm.mul (h.product_measurable l).norm).const_smul D
    rw [errors_cons]
    refine ⟨hq.add ha,(eLpNorm_add_le hq ha (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_⟩
    rw [errorCost,add_mul,ENNReal.ofReal_add (by positivity)
      (mul_nonneg (errorCost_nonneg hB hd L) (Real.sqrt_nonneg _))]
    apply add_le_add _ hb
    rw [eLpNorm_const_smul,abs_factor,← ofReal_norm,Real.norm_of_nonneg hd,mul_assoc,
      ENNReal.ofReal_mul hd]
    exact mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hprod) _

end Curvature.Harmonic.ExteriorChart.Induction
