import Curvature.Wave.Commuted

/-!
# Time and spatial coefficients in the differentiated energy identity

In Lemma 18.25 all derivative terms are bounded by the actual maximum
over the finite mixed jet. The leading time derivative is taken within
the interval. Spatial derivatives use the whole Euclidean slice.

See `st:a3-linear-wave:support-independent`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ}
open Sobolev
open Multipliers (coefficient_norm coefficient_zero coefficient_apply)
namespace System.Bounded

variable (h : S.Bounded T lam Λ) {t : ℝ}

abbrev timeCoeff (m : ℕ) (t : ℝ) : Coeff d q := Multipliers.coefficient (h.a₀ m t) 0

abbrev spaceCoeff (j : Fin d) (m : ℕ) (t : ℝ) : Coeff d q :=
  Multipliers.coefficient (h.a j m t) 0

abbrev lowerCoeff (m : ℕ) (t : ℝ) : Coeff d q := Multipliers.coefficient (h.b m t) 0

abbrev dtCoeff (t : ℝ) : Coeff d q :=
  Multipliers.coefficient (h.A₀_bounded.curve h.time h.A₀_smooth 0 1 t) 0

abbrev dxCoeff (j : Fin d) (t : ℝ) : Coeff d q :=
  Multipliers.coefficient (h.a j 1 t) (Mixed.unitIndex j)

theorem timeCoeff_apply (m : ℕ) (ht : t ∈ Icc 0 T) (x : Eucl d) :
    h.timeCoeff m t x = S.A₀ (t,x) := by
  rw [timeCoeff,coefficient_zero,a₀,h.A₀_bounded.field_zero h.time h.A₀_smooth m ht]

theorem spaceCoeff_apply (j : Fin d) (m : ℕ) (ht : t ∈ Icc 0 T) (x : Eucl d) :
    h.spaceCoeff j m t x = S.A j (t,x) := by
  rw [spaceCoeff,coefficient_zero,a,(h.A_bounded j).field_zero h.time (h.A_smooth j) m ht]

theorem lowerCoeff_apply (m : ℕ) (ht : t ∈ Icc 0 T) (x : Eucl d) :
    h.lowerCoeff m t x = S.B (t,x) := by
  rw [lowerCoeff,coefficient_zero,b,h.B_bounded.field_zero h.time h.B_smooth m ht]

theorem dtCoeff_continuous : ContinuousOn h.dtCoeff (Icc 0 T) :=
  (Commuted.coefficient_continuous 0).comp_continuousOn
    (h.A₀_bounded.curve_continuous h.time h.A₀_smooth 0 1)

theorem dtCoeff_apply (ht : t ∈ Icc 0 T) (x : Eucl d) :
    h.dtCoeff t x = mixedPartial T (mixedIndex 1 0) S.A₀ (t,x) := by
  rw [dtCoeff,coefficient_zero,h.A₀_bounded.field_one h.time h.A₀_smooth 0 ht]
  simpa only [timePartial,iteratedDerivWithin_one,dt] using
    timePartial_eq h.time h.A₀_smooth 1 (show (t,x) ∈ slab T from ht)

theorem timeCoeff_derivative (m : ℕ) (ht : t ∈ Icc 0 T) (x : Eucl d) :
    HasDerivWithinAt (fun s => h.timeCoeff m s x) (h.dtCoeff t x) (Icc 0 T) t := by
  rw [h.dtCoeff_apply ht]
  have H := mixedPartial_time h.time h.A₀_smooth 0 0 ht x
  rw [mixedIndex_zero,mixedPartial_zero] at H
  exact H.congr_of_mem (fun s hs => h.timeCoeff_apply m hs x) ht

theorem spaceCoeff_derivative (m : ℕ) (ht : t ∈ Icc 0 T) (j : Fin d) (x : Eucl d) :
    HasLineDerivAt ℝ (h.spaceCoeff j m t) (h.dxCoeff j t x) x (axis j) := by
  have he : ⇑(h.spaceCoeff j m t) = fun y => S.A j (t,y) :=
    funext (h.spaceCoeff_apply j m ht)
  have hc := smooth_slice (h.A_smooth j) ht
  have hj : Mixed.unitIndex j ∈ indices d 1 := by simp [Mixed.unitIndex,Pi.single_apply]
  rw [he,dxCoeff,coefficient_apply _ hj,a,(h.A_bounded j).field_zero h.time (h.A_smooth j) 1 ht]
  have H := Mixed.derivs_step axis hc.contDiffOn isOpen_univ 0 j (mem_univ x)
  rw [zero_add,Mixed.derivs_zero] at H
  rw [H]
  exact ((hc.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt _

theorem dtCoeff_bound {m : ℕ} (hm : 1 ≤ m) (ht : t ∈ Icc 0 T) :
    ‖h.dtCoeff t‖ ≤ S.M T m := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  rw [h.dtCoeff_apply ht]
  exact h.mixed_le (some none) (by simp [mixedIndex_sum,hm]) (p := (t,x)) ht

theorem dxCoeff_bound {m : ℕ} (hm : 1 ≤ m) (ht : t ∈ Icc 0 T) (j : Fin d) :
    ‖h.dxCoeff j t‖ ≤ S.M T m :=
  (coefficient_norm _ _).trans (h.a_bound j hm ht)

theorem lowerCoeff_bound (m : ℕ) (ht : t ∈ Icc 0 T) :
    ‖h.lowerCoeff m t‖ ≤ S.M T m :=
  (coefficient_norm _ _).trans (h.b_bound le_rfl ht)

end System.Bounded
end Curvature.Wave
