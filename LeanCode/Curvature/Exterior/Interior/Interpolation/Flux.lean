import Curvature.Exterior.Interior.Interpolation.Power
import Curvature.Exterior.Interior.Interpolation.Weighted
import Curvature.Weighted.WeakCalculus.Integration

/-!
# Compact test field for gradient interpolation

For `st:fd094-1:schauder-step` take the vector power of the
already weighted gradient. Differentiating the outer cutoff and the
inner one leaves the second derivative with exactly two weights.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Interior.Interpolation

open Parabolic.Continuation.GN (power power_smooth)
open Sobolev (axis CompactIn local_integration_by_parts)
open Extension.Ball.Density (D₁ D₂ first)
open RadialCutoff (c₀)

set_option synthInstance.maxSize 3072

variable {p r s : ℝ} {u : Space → ℝ} {x : Space}

def gradientMap : (Space →L[ℝ] ℝ) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := first
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def v (r s : ℝ) (u : Space → ℝ) (x : Space) : Space := χ r s x • D₁ u x

def A (r s : ℝ) (u : Space → ℝ) (x : Space) : Array3 := χ r s x ^ 2 • D₂ u x

def Z (r s p : ℝ) (u : Space → ℝ) (x : Space) : Space :=
  χ r s x • power (p-2) (v r s u x)

def divZ (r s p : ℝ) (u : Space → ℝ) (x : Space) :=
  ∑ i, fderiv ℝ (fun y => Z r s p u y i) x (axis i)

theorem gradient_smooth (hu : ContDiffOn ℝ ∞ u (O s)) :
    ContDiffOn ℝ ∞ (D₁ u) (O s) :=
  gradientMap.contDiff.comp_contDiffOn (hu.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp))

theorem gradient_derivative (hu : ContDiffOn ℝ ∞ u (O s)) (hx : x ∈ O s) (i : Fin 3) :
    fderiv ℝ (D₁ u) x (axis i) = D₂ u x i := by
  have hd := ((hu.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).contDiffAt
    (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  exact DFunLike.congr_fun (gradientMap.hasFDerivAt.comp x hd.hasFDerivAt).fderiv _

variable (hr : 0 < r) (hrs : r < s) (hu : ContDiffOn ℝ ∞ u (O s)) (hp : 2 < p)
include hr hrs hu

theorem v_smooth : ContDiffOn ℝ ∞ (v r s u) (O s) :=
  (RadialCutoff.smooth _ hr hrs).contDiffOn.smul (gradient_smooth hu)

theorem v_derivative (hx : x ∈ O s) (i : Fin 3) :
    χ r s x • fderiv ℝ (v r s u) x (axis i) =
      D₁ (χ r s) x i • v r s u x + A r s u x i := by
  have hc : DifferentiableAt ℝ (χ r s) x :=
    (RadialCutoff.smooth _ hr hrs).differentiable (by simp) x
  have hg := ((gradient_smooth hu).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  unfold v A
  rw [fderiv_fun_smul hc hg,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    gradient_derivative hu hx,smul_add,smul_smul,← sq,PiLp.smul_apply,add_comm]
  exact congrArg (· + _) (smul_comm _ _ _)

include hp

theorem Z_smooth : ContDiffOn ℝ 1 (Z r s p u) (O s) :=
  ((RadialCutoff.smooth _ hr hrs).of_le (by simp)).contDiffOn.smul
    ((power_smooth (sub_pos.mpr hp)).comp_contDiffOn ((v_smooth hr hrs hu).of_le (by simp)))

theorem Z_derivative (hx : x ∈ O s) (i : Fin 3) :
    fderiv ℝ (fun y => Z r s p u y i) x (axis i) =
      (D₁ (χ r s) x i • power (p-2) (v r s u x) +
        fderiv ℝ (power (p-2)) (v r s u x)
          (D₁ (χ r s) x i • v r s u x + A r s u x i)) i := by
  have hc : DifferentiableAt ℝ (χ r s) x :=
    (RadialCutoff.smooth _ hr hrs).differentiable (by simp) x
  have hd := ((Z_smooth hr hrs hu hp).contDiffAt
    (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have hv := ((v_smooth hr hrs hu).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have he := (power_smooth (V := Space) (sub_pos.mpr hp)).differentiable one_ne_zero (v r s u x)
  have hi : fderiv ℝ (fun y => Z r s p u y i) x (axis i) =
      fderiv ℝ (Z r s p u) x (axis i) i :=
    DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv _
  rw [hi,← v_derivative hr hrs hu hx i,map_smul]
  change (fderiv ℝ (fun y => χ r s y • (power (p-2) ∘ v r s u) y) x (axis i)) i = _
  rw [fderiv_fun_smul hc (he.comp x hv),fderiv_comp _ he hv,add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,add_comm]
  rfl

theorem divZ_bound (hx : x ∈ O s) :
    |divZ r s p u x| ≤ p * (c₀*(s-r)⁻¹ * ‖v r s u x‖ + ‖A r s u x‖) * ‖v r s u x‖^(p-2) := by
  unfold divZ
  simp_rw [Z_derivative hr hrs hu hp hx]
  have h := divergence_le (sub_pos.mpr hp) (D₁ (χ r s) x) (v r s u x) (A r s u x)
  rw [sub_add_cancel] at h
  have hd : ‖D₁ (χ r s) x‖ ≤ c₀*(s-r)⁻¹ := (RadialCutoff.jet_bounds le_rfl hr hrs _ _).1
  have hpos : 0 < p := by linarith
  exact h.trans (by gcongr)

end Curvature.Exterior.Interior.Interpolation
