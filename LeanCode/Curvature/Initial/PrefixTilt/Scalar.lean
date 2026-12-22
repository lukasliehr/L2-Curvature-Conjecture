import Curvature.Initial.PrefixTilt.Connection
import Curvature.Initial.FirstOrder.Scalar

/-!
# Cartesian estimates for fields with zero incoming trace

For `st:PI-regx:forced-strip:tilt`, apply the first-order argument
to scalar Cartesian components. The smooth representative is
available on the whole closed region. The ordinary derivative
is measured in strip volume. The leaf estimate uses unweighted
plane volume and includes the two end slices.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixTilt
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region)
open FirstOrder (stripVolume product planeCost)
open SpatialBounds (partialLength)

variable {b : ℝ} {g : Field} {f dt : Label → ℝ} {h : Ambient → ℝ}

theorem scalar_components (hh : ∀ x ∈ region b f, ContDiffAt ℝ ∞ h x) :
    FirstOrder.Components b g f (fun _ : Unit => h)
      (fun x => ‖h x‖) (fun x => ‖fderiv ℝ h x‖) 1 := by
  have hc : ContDiffOn ℝ 1 h (region b f) :=
    fun x hx => ((hh x hx).of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).contDiffWithinAt
  have hd : ContinuousOn (fderiv ℝ h) (region b f) :=
    fun x hx => ((hh x hx).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  refine ⟨le_rfl,hc.continuousOn.norm,hd.norm,fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,
    hc.norm_sq ℝ,?_,fun _ => hc,?_,?_,?_⟩
  · intro x hx
    have hu := (hh x (interior_subset hx)).differentiableAt (by simp)
    rw [hu.hasFDerivAt.norm_sq.fderiv,two_smul]
    have he := (innerSL ℝ (h x)).opNorm_comp_le (fderiv ℝ h x)
    rw [innerSL_apply_norm] at he
    refine (norm_add_le ..).trans ?_
    linarith [mul_nonneg (norm_nonneg (h x)) (norm_nonneg (fderiv ℝ h x))]
  · intro _ _ _; rw [one_mul,Real.norm_eq_abs]
  · intro _ _; simp [Real.norm_eq_abs]
  intro _ x _
  rw [one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

def scalarCost : ℝ≥0∞ := 2048 * 3073 + planeCost * (2 * (8 * 3073 + 8 * 8))

theorem scalarCost_finite : scalarCost < ⊤ := by
  have ht := FirstOrder.planeCost_finite
  unfold scalarCost
  finiteness

theorem scalarCost_pos : 0 < scalarCost :=
  lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 2048 * 3073) le_self_add

theorem scalar (m : GraphMeasures.Data b g f dt)
    (hh : ∀ x ∈ region b f, ContDiffAt ℝ ∞ h x)
    (hz : ∀ y, h (Φ f (-2,y)) = 0) :
    eLpNorm h 4 (stripVolume b g f) +
      (⨆ s ∈ times b, eLpNorm (fun y => h (Φ f (s,y))) 4 volume) ≤
      scalarCost * eLpNorm (fderiv ℝ h) 2 (stripVolume b g f) := by
  let V := eLpNorm (fderiv ℝ h) 2 (stripVolume b g f)
  by_cases hv : V = ⊤
  · rw [show eLpNorm (fderiv ℝ h) 2 (stripVolume b g f) = ⊤ from hv,
      ENNReal.mul_top scalarCost_pos.ne']
    exact le_top
  have hc := scalar_components (g := g) hh
  have he := FirstOrder.zero_trace m hc (fun _ => hz)
  have hl := FirstOrder.four m hc
  simp only [FirstOrder.energy,eLpNorm_norm] at he hl
  have h₀ := (FirstOrder.product_lower m (hc.smooth ()).continuousOn
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (mul_le_mul_right (le_self_add.trans he) _)
  have hd : ContinuousOn (fderiv ℝ h) (region b f) :=
    fun x hx => ((hh x hx).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have h₁ := (FirstOrder.product_derivative m (hc.smooth ())).trans
    (mul_le_mul_right (FirstOrder.product_lower m hd (by norm_num)) _)
  have hp := FirstOrder.pull_smooth m (hc.smooth ())
  have ht : V < ⊤ := lt_top_iff_ne_top.mpr hv
  obtain ⟨z,hz',hb⟩ := FirstOrder.traces m.lower hp
    ⟨hp.continuousOn.aestronglyMeasurable (GraphMeasures.measurable_box b),
      h₀.trans_lt (by change 8 * (3073 * V) < ⊤; finiteness)⟩
    ⟨FirstOrder.diff_measurable m.lower hp,
      h₁.trans_lt (by change 8 * (8 * V) < ⊤; finiteness)⟩
  rw [scalarCost,add_mul]
  refine add_le_add (hl.trans ((mul_le_mul_right he _).trans_eq (mul_assoc ..).symm)) ?_
  refine iSup₂_le fun s hs => ?_
  let t : times b := ⟨s,hs⟩
  have hn : ‖z t‖ₑ ≤ ‖z‖ₑ := enorm_le_iff_norm_le.mpr (z.norm_coe_le_norm t)
  exact (FirstOrder.leaf_norms (hz' t)).2.trans
    ((mul_le_mul_right (hn.trans (hb.trans (mul_le_mul_right (add_le_add h₀ h₁) _))) _).trans_eq
      (by ring))

end Curvature.Initial.PrefixTilt
