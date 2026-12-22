import Curvature.Optical.Massive.Products.Heat.Bounds

/-!
# Constant families on the unit interval

A literal supremum of the constant heat outputs recovers the
fixed area Besov norm. The bulk norm instead uses the fixed
unweighted heat list. Both Fourier norms recover the same Euclidean
Besov norm.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X Cutoff)
open Sharp.Frame (Leaf ListSpace)
open Sharp.HeatComparison (fixedHeat fixedHeat_eq fixedFourier_eq)
open Heat (Profiles)
open Heat.Parameter (Time Lists)
open Hodge (intervalMeasure interval_mass)

theorem T_constant (q : Mode) (c : ℝ≥0∞) : T q (fun _ : Time 1 => c) = c := by
  cases q with
  | two =>
    rw [T_two,eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,interval_mass,
      ENNReal.ofReal_one,ENNReal.one_rpow,mul_one,enorm_eq_self]
  | sup =>
    letI : Nonempty (Time 1) := ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩⟩
    rw [T_sup,iSup_const]

theorem constant_admissible {E : Type*} [NormedAddCommGroup E] (q : Mode)
    (u : Sobolev.L2Class 2 E) :
    Admissible q (fun z : Time 1 × X => u z.2) (fun _ => u) :=
  ⟨((Lp.stronglyMeasurable u).comp_measurable measurable_snd).aestronglyMeasurable,
    fun _ => .of_forall fun _ => EventuallyEq.rfl,fun _ _ => EventuallyEq.rfl⟩

namespace Small

variable {C₀ h η : ℝ} {r : ℕ} (D : Small C₀ h η) (p : Profiles) (C : Cutoff)
    (v : D.leaf.Pivot r)

theorem constant_X (q : Mode) :
    realX C q (fun _ : Time 1 => D.leaf.read r v) =
      Sharp.realSpatialBesov C (Sharp.realL2 (ListSpace r) (D.leaf.read r v)) := by
  rw [fixedFourier_eq]
  exact tsum_congr fun j => T_constant q (Sharp.Bands.d D.leaf C v j)

theorem constant_areaBlock (j : ℕ) (t : Time 1) :
    D.constant.areaBlock p (fun _ => D.leaf.read r v) j t =
      Sharp.Bands.heat D.leaf p j v := by
  change Sharp.Bands.heat D.leaf p j ((D.leaf.read r).symm (D.leaf.read r v)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem constant_Ysup :
    D.constant.Yq p .sup (fun _ => D.leaf.read r v) = fixedHeat p D.leaf v := by
  rw [fixedHeat_eq]
  unfold Family.Yq Z
  simp only [D.constant_areaBlock,Sharp.Bands.a]
  exact tsum_congr fun j => T_constant .sup ‖Sharp.Bands.heat D.leaf p j v‖ₑ

theorem constant_Ytwo :
    D.constant.Yq p .two (fun _ => D.leaf.read r v) =
      ∑' j, ‖D.leaf.read r (Sharp.Bands.heat D.leaf p j v)‖ₑ := by
  unfold Family.Yq Z
  simp only [Family.block,D.constant_areaBlock]
  exact tsum_congr fun j => T_constant .two ‖D.leaf.read r (Sharp.Bands.heat D.leaf p j v)‖ₑ

theorem fixed_heat :
    (ENNReal.ofReal (heatCost C₀ r p))⁻¹ *
      Sharp.realSpatialBesov C (Sharp.realL2 (ListSpace r) (D.leaf.read r v)) ≤
      fixedHeat p D.leaf v ∧
    fixedHeat p D.leaf v ≤ ENNReal.ofReal (heatCost C₀ r p) *
      Sharp.realSpatialBesov C (Sharp.realL2 (ListSpace r) (D.leaf.read r v)) := by
  have hh := D.constant.heat_comparison p C (constant_admissible .sup (D.leaf.read r v))
  rwa [Xq_eq C (constant_admissible .sup (D.leaf.read r v)),
    D.constant.Y_eq p (constant_admissible .sup (D.leaf.read r v)),
    D.constant_X,D.constant_Ysup] at hh

end Small
end Curvature.Optical.Massive
