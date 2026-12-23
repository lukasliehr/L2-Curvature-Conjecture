import Curvature.Optical.Alignment.Data
import Curvature.Optical.InitialCap.LowNorms
import Curvature.Initial.Cap.Dyadic

/-!
# The metric row on the initial slice

For Lemma `st:fd152-4:alignment`. By the cap metric lemma the physical metric `g = g(0)` of a cap
input of size `ε_in` satisfies `‖g-I‖_∞ + ‖∂g‖₂ + ‖∂²g‖₂ ≤ C₁ε_in`, with the Euclidean lengths of
the Cartesian arrays and all ordered second derivatives. The shell bounds give `g(x) → I` at
infinity.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space)
open AngularCutoff.Rotation (arrayL2 arrayD)
open AngularCutoff.Rotation.FrameChart (metricD)
open Initial
open Initial.Annulus (CutoffInput Parameters)
open Parabolic.Graph (Field)
open RicciCoordinates (Mat form form_axis)
open Sobolev (axis classicalGradient)
open Weighted (unweightedNorm)

variable {h : Field}

/-- The Cartesian components of the matrix form are the entries of the matrix. -/
theorem metricD_form (hh : ContDiff ℝ ∞ h) (I : Fin 3 × Fin 3 × Fin 3) (x : Space) :
    metricD (fun y => form (h y)) I x = classicalGradient h x I.1 I.2.1 I.2.2 := by
  have he : (fun y => form (h y) (axis I.2.1) (axis I.2.2)) =
      fun y => Optical.InitialCap.entryL I.2.1 I.2.2 (h y) := funext fun y => form_axis _ _ _
  have hd := (Optical.InitialCap.entryL I.2.1 I.2.2).hasFDerivAt.comp x
    (hh.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (fun y => form (h y) (axis I.2.1) (axis I.2.2)) x (axis I.1) = _
  rw [he]
  exact DFunLike.congr_fun hd.fderiv (axis I.1)

theorem arrayD_form (hh : ContDiff ℝ ∞ h) (I : Fin 3 × Fin 3 × Fin 3 × Fin 3) (x : Space) :
    arrayD (metricD fun y => form (h y)) I x =
      classicalGradient (classicalGradient h) x I.1 I.2.1 I.2.2.1 I.2.2.2 := by
  have he : metricD (fun y => form (h y)) I.2 = fun y =>
      Optical.InitialCap.slotL I.2.1 I.2.2.1 I.2.2.2 (classicalGradient h y) :=
    funext fun y => metricD_form hh I.2 y
  have hd := (Optical.InitialCap.slotL I.2.1 I.2.2.1 I.2.2.2).hasFDerivAt.comp x
    ((Cap.gradient_smooth hh).differentiable (by simp) x).hasFDerivAt
  rw [arrayD,he]
  exact DFunLike.congr_fun hd.fderiv (axis I.1)

/-- The Euclidean length of the entries is the Frobenius norm. -/
theorem frobenius_entries (M : Mat 3) : ∑ I : Fin 3 × Fin 3, M I.1 I.2 ^ 2 = ‖M‖ ^ 2 := by
  rw [Fintype.sum_prod_type,frobenius_norm_sq]

theorem gradient_entries_sq (V : Sobolev.Gradient 3 (Mat 3)) :
    ∑ I : Fin 3 × Fin 3 × Fin 3, V I.1 I.2.1 I.2.2 ^ 2 = ‖V‖ ^ 2 := by
  rw [Fintype.sum_prod_type,Sobolev.gradient_norm_sq]
  exact Finset.sum_congr rfl fun i _ => frobenius_entries (V i)

/-- The `L²` norm of the array of first derivatives of the metric. -/
theorem arrayL2_metricD (hh : ContDiff ℝ ∞ h) :
    arrayL2 (metricD fun y => form (h y)) = eLpNorm (classicalGradient h) 2 volume := by
  refine Eq.trans (congrArg (fun f => eLpNorm f 2 volume) (funext fun x => ?_)) (eLpNorm_norm _)
  rw [← Real.sqrt_sq (norm_nonneg (classicalGradient h x)),← gradient_entries_sq]
  simp only [metricD_form hh]

/-- The `L²` norm of the array of all ordered second derivatives of the metric. -/
theorem arrayL2_arrayD (hh : ContDiff ℝ ∞ h) : arrayL2 (arrayD (metricD fun y => form (h y))) =
    eLpNorm (classicalGradient (classicalGradient h)) 2 volume := by
  refine Eq.trans (congrArg (fun f => eLpNorm f 2 volume) (funext fun x => ?_)) (eLpNorm_norm _)
  rw [← Real.sqrt_sq (norm_nonneg (classicalGradient (classicalGradient h) x)),
    Sobolev.gradient_norm_sq,Fintype.sum_prod_type]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun l _ => ?_)
  rw [← gradient_entries_sq]
  exact Finset.sum_congr rfl fun I _ => by rw [arrayD_form hh (l,I) x]

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

theorem cap_row (D : CutoffInput p) {G : Space → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hG : ∀ x, G x = form (D.h x)) :
    (⨆ x, ENNReal.ofReal (√(∑ I : Fin 3 × Fin 3, (G x (axis I.1) (axis I.2) -
      if I.1 = I.2 then 1 else 0) ^ 2))) + (arrayL2 (metricD G) + arrayL2 (arrayD (metricD G))) ≤
        ENNReal.ofReal (100 * p.W.C * D.d.η.toReal) := by
  obtain rfl : G = fun x => form (D.h x) := funext hG
  have hh := D.physical_smooth.1
  have hC := zero_lt_one.trans_le p.W.ge_one
  have hb : 0 ≤ 25 * p.W.C * D.d.η.toReal := by positivity
  have H := Cap.low_bound D
  have h₁ := (Optical.InitialCap.low_bounds hh D.physical_smooth.2 hb H).1
  rw [Cap.low,Cap.integer_global (Cap.gradient_smooth hh)] at H
  have h₂ := (le_add_self.trans le_self_add).trans H
  have h₃ := Optical.InitialCap.low_two h₂
  have h₄ := Optical.InitialCap.low_gradient_two (Cap.gradient_smooth hh) h₂
  rw [arrayL2_metricD hh,arrayL2_arrayD hh]
  refine (add_le_add (iSup_le fun x => ENNReal.ofReal_le_ofReal (?_ : _ ≤ 25*p.W.C*D.d.η.toReal))
    (add_le_add h₃ h₄)).trans ?_
  · have he : ∑ I : Fin 3 × Fin 3, (form (D.h x) (axis I.1) (axis I.2) -
        if I.1 = I.2 then 1 else 0) ^ 2 = ‖D.h x - 1‖ ^ 2 := by
      rw [← frobenius_entries]
      refine Finset.sum_congr rfl fun I _ => congrArg (· ^ 2) ?_
      exact congrArg₂ (· - ·) (form_axis _ _ _) (Matrix.one_apply (i := I.1) (j := I.2)).symm
    rw [he,Real.sqrt_sq (norm_nonneg _)]
    exact h₁ x
  · rw [← ENNReal.ofReal_add hb (by positivity),← ENNReal.ofReal_add hb (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem cap_infinity (D : CutoffInput p) {G : Space → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hG : ∀ x, G x = form (D.h x)) :
    Tendsto G (cocompact Space) (𝓝 (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)) := by
  obtain rfl : G = fun x => form (D.h x) := funext hG
  have hC := Cap.decayCost_nonneg p 0
  have hn : Tendsto (fun x : Space => ‖x‖) (cocompact Space) atTop := tendsto_norm_cocompact_atTop
  have hz : Tendsto (fun x : Space => Cap.decayCost p 0 * D.d.η.toReal / (4 * ‖x‖))
      (cocompact Space) (𝓝 0) :=
    (hn.const_mul_atTop (by norm_num : (0:ℝ) < 4)).const_div_atTop _
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ hz)
  filter_upwards [hn.eventually_ge_atTop 1] with x hx
  have h := Cap.scaled_ordered D hx (le_refl 0) le_rfl
    (le_mul_of_one_le_left (norm_nonneg x) one_le_two)
  rw [pow_zero,one_mul,Cap.ordered_zero] at h
  refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans h)
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun u v => ?_
  exact Optical.InitialCap.form_near (D.h x) u v

end Curvature.Strategy.Provisional
