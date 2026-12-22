import Curvature.Exterior.GreenLapse.Abstract.Basic

/-!
# Small-set bounds in terms of physical radius

For `st:fd094-1:green-lapse`, only the upper volume bound enters.
These estimates apply to the inverse of any nonnegative unit source.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (SobolevBound)
open Green (Source UnitSource inverse)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {S V r : ℝ} {D : Set M} {q : Source hg}
local notation "μ" => volumeMeasure hg

omit [T2Space M] in
private theorem scale {a : ℝ} (ha : 0 ≤ a) (hV : 0 ≤ V) (hr : 0 < r)
    (hv : μ D ≤ ENNReal.ofReal (V*r^3)) :
    (μ).real D ^ a ≤ V^a * r^(3*a) := by
  refine (Real.rpow_le_rpow measureReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hv) ha).trans_eq ?_
  rw [Real.mul_rpow hV (by positivity),Real.rpow_mul hr.le]
  norm_num

theorem unit_square (h : SobolevBound hg S) (hV : 0 ≤ V) (hr : 0 < r)
    (hv : μ D ≤ ENNReal.ofReal (V*r^3)) (hq : UnitSource q) :
    let U := (inverse h q).value
    IntegrableOn (fun x => U x ^ 2) D μ ∧
      (∫ x in D, U x ^ 2 ∂μ) ≤ squareCost S V * r := by
  intro U
  have hd := hv.trans_lt ENNReal.ofReal_lt_top
  have hm : MemLp (⇑U) 2 ((μ).restrict D) :=
    ⟨(Lp.aestronglyMeasurable _).restrict,
      (Green.inverse_small_set h hq EventuallyEq.rfl hd).1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨(memLp_two_iff_integrable_sq hm.1).mp hm,
    (Green.inverse_square h hq EventuallyEq.rfl hd).trans ?_⟩
  have hb := scale (a := 1/3) (by norm_num) hV hr hv
  norm_num at hb
  rw [squareCost,mul_assoc (3*S^4)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem unit_first (h : SobolevBound hg S) (hV : 0 ≤ V) (hr : 0 < r)
    (hv : μ D ≤ ENNReal.ofReal (V*r^3)) (hq : UnitSource q) :
    let U := (inverse h q).value
    IntegrableOn (⇑U) D μ ∧ (∫ x in D, U x ∂μ) ≤ firstCost S V * r^2 := by
  intro U
  have hd := hv.trans_lt ENNReal.ofReal_lt_top
  have hm : MemLp (⇑U) 1 ((μ).restrict D) :=
    ⟨(Lp.aestronglyMeasurable _).restrict,
      (Green.inverse_small_set h hq EventuallyEq.rfl hd).2.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨memLp_one_iff_integrable.mp hm,(Real.le_norm_self _).trans
    ((norm_integral_le_integral_norm _).trans ?_)⟩
  rw [integral_norm_eq_lintegral_enorm hm.1]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (Green.inverse_moments h hq EventuallyEq.rfl hd).2).trans ?_
  have hb := scale (a := 2/3) (by norm_num) hV hr hv
  norm_num at hb
  rw [firstCost,mul_assoc (3/2*S^2)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end Curvature.Exterior.GreenLapse
