import Curvature.Extension.Radial.LocalIntegral
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Classical derivatives of a homogeneous kernel

The homogeneous representative of each derivative uses its classical
value off the origin and the value zero at the origin.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Radial

open Sobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : X → V} {m : ℤ}

open Classical in
def lowerKernel (γ : MultiIndex 3) (K : X → V) (x : X) : V :=
  if x = 0 then 0 else directional (coordinateDirections γ) K x

@[simp] theorem lowerKernel_zero (γ : MultiIndex 3) (K : X → V) :
    lowerKernel γ K 0 = 0 := by simp [lowerKernel]

theorem lowerKernel_off (γ : MultiIndex 3) (K : X → V) {x : X} (hx : x ≠ 0) :
    lowerKernel γ K x = directional (coordinateDirections γ) K x := by
  simp [lowerKernel, hx]

theorem lowerKernel_smooth (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (γ : MultiIndex 3) (x : X) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (lowerKernel γ K) x := by
  have hh (vs : List X) : ContDiffAt ℝ ∞ (directional vs K) x := by
    induction vs with
    | nil => exact hc _ hx
    | cons v vs ih =>
      rw [directional]
      exact (ih.fderiv_right (by simp)).clm_apply contDiffAt_const
  apply (hh (coordinateDirections γ)).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy using lowerKernel_off γ K hy

theorem lowerKernel_iterated (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (γ : MultiIndex 3) {x : X} (hx : x ≠ 0) :
    let vs := coordinateDirections γ
    lowerKernel γ K x = iteratedFDeriv ℝ vs.length K x vs.get := by
  let vs := coordinateDirections γ
  have h : ContDiffOn ℝ vs.length K {y | y ≠ 0} := fun y hy ↦
    ((hc y hy).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffWithinAt
  have he := directional_eq_iteratedFDeriv isOpen_ne h le_rfl vs.get hx
  rw [List.ofFn_get] at he
  exact (lowerKernel_off _ _ hx).trans he

theorem lowerKernel_homogeneous (hK : Homogeneous m K)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (γ : MultiIndex 3) :
    Homogeneous (m - ((∑ j, γ j : ℕ) : ℤ)) (lowerKernel γ K) := by
  intro t ht x hx
  rw [lowerKernel_iterated hc γ (smul_ne_zero ht.ne' hx), lowerKernel_iterated hc γ hx]
  rw [hK.derivative hc _ t ht x hx, smul_apply,
    ← coordinateDirections_length γ]

theorem lowerKernel_gain {d : ℕ} (hK : Homogeneous ((d : ℤ)-3) K)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (γ : MultiIndex 3) (hγ : (∑ j, γ j) ≤ d) :
    Homogeneous (((d - ∑ j, γ j : ℕ) : ℤ)-3) (lowerKernel γ K) := by
  rw [Nat.cast_sub hγ, sub_right_comm]
  exact lowerKernel_homogeneous hK hc γ

theorem lowerKernel_integrableOn_ball {d : ℕ} (hd : d=1 ∨ d=2)
    (hK : Homogeneous ((d : ℤ)-3) K) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (γ : MultiIndex 3) (hγ : (∑ j, γ j) < d) (A : ℝ) :
    IntegrableOn (lowerKernel γ K) (ball 0 A) :=
  homogeneous_integrableOn_ball (d := d - ∑ j, γ j) (by omega)
    (lowerKernel_gain hK hc γ hγ.le) (lowerKernel_zero _ _) (lowerKernel_smooth hc γ) A

end Curvature.Extension.Radial
