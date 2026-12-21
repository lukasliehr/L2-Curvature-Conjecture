import Curvature.Einstein.Weights.Radial
import Curvature.Einstein.Weights.Truncated

/-!
# Smooth spatial cutoff and the truncated Sobolev weights

Definition `st:einstein-b:weights`. The chosen profile is the smooth
transition translated by one. Its derivative is supported on the
closed transition interval and the cutoff constant is its exact
supremum in absolute value.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Weights
open Sobolev (Domain)

def smoothProfile (s : ℝ) : ℝ := Real.smoothTransition (s-1)

def smoothExterior (L : ℝ) : Domain 3 → ℝ := radial smoothProfile L

def profileBound : ℝ := sSup (Set.range fun s => |deriv smoothProfile s|)

theorem smoothProfile_smooth : ContDiff ℝ ∞ smoothProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem smoothProfile_bounds (s : ℝ) : smoothProfile s ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem smoothProfile_zero (s : ℝ) (hs : s ≤ 1) : smoothProfile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

theorem smoothProfile_one (s : ℝ) (hs : 2 ≤ s) : smoothProfile s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s-1)

theorem smoothProfile_deriv_support : tsupport (deriv smoothProfile) ⊆ Icc (1:ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  apply Function.support_subset_iff'.mpr
  intro s hs
  rcases not_and_or.mp hs with hl|hu
  · have hm : IsLocalMin smoothProfile s := .of_forall fun y =>
      (smoothProfile_zero _ (le_of_not_ge hl)).le.trans (smoothProfile_bounds y).1
    exact hm.deriv_eq_zero
  · have hm : IsLocalMax smoothProfile s := .of_forall fun y =>
      (smoothProfile_bounds y).2.trans (smoothProfile_one _ (le_of_not_ge hu)).ge
    exact hm.deriv_eq_zero

theorem profileBound_finite : BddAbove (Set.range fun s => |deriv smoothProfile s|) := by
  have hc := (smoothProfile_smooth.continuous_deriv (by simp)).abs
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (hc.continuousOn (s := Icc (1:ℝ) 2))
  refine ⟨max C 0,?_⟩
  rintro _ ⟨s,rfl⟩
  by_cases hs : s ∈ Icc (1:ℝ) 2
  · exact (hC ⟨s,hs,rfl⟩).trans (le_max_left _ _)
  · change |deriv smoothProfile s| ≤ max C 0
    rw [image_eq_zero_of_notMem_tsupport (mt (@smoothProfile_deriv_support s) hs),abs_zero]
    exact le_max_right _ _

theorem smoothProfile_deriv (s : ℝ) : |deriv smoothProfile s| ≤ profileBound :=
  le_csSup profileBound_finite (mem_range_self s)

theorem profileBound_nonneg : 0 ≤ profileBound := (abs_nonneg _).trans (smoothProfile_deriv 0)

variable {L : ℝ} {x : Domain 3}

theorem smoothExterior_smooth (hL : 1 ≤ L) : ContDiff ℝ ∞ (smoothExterior L) :=
  radial_regular smoothProfile_smooth smoothProfile_zero (zero_lt_one.trans_le hL)

theorem smoothExterior_bounds (L : ℝ) (x : Domain 3) : smoothExterior L x ∈ Icc (0:ℝ) 1 :=
  smoothProfile_bounds _

theorem smoothExterior_zero (hL : 1 ≤ L) (hx : ‖x‖ ≤ L) : smoothExterior L x = 0 :=
  radial_zero smoothProfile_zero (zero_lt_one.trans_le hL) hx

theorem smoothExterior_one (hL : 1 ≤ L) (hx : 2*L ≤ ‖x‖) : smoothExterior L x = 1 :=
  radial_one smoothProfile_one (zero_lt_one.trans_le hL) hx

theorem smoothExterior_fderiv (L : ℝ) (hx : x ≠ 0) :
    fderiv ℝ (smoothExterior L) x =
      (deriv smoothProfile (‖x‖/L) / (L * ‖x‖)) • innerSL ℝ x :=
  radial_fderiv (smoothProfile_smooth.differentiable (by simp)) L hx

theorem smoothExterior_deriv (hL : 1 ≤ L) (x : Domain 3) :
    ‖fderiv ℝ (smoothExterior L) x‖ ≤ profileBound/L :=
  radial_deriv (smoothProfile_smooth.differentiable (by simp)) smoothProfile_zero
    smoothProfile_deriv (zero_lt_one.trans_le hL) x

end Curvature.Einstein.Weights
