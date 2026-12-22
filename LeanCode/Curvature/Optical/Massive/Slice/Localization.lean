import Curvature.Optical.Massive.Slice.Localization.Cutoff
import Curvature.Optical.Massive.Slice.Localization.Leibniz
import Curvature.Optical.Massive.Graph.Equivalent
import Curvature.Optical.Massive.Leaf

/-!
# The localized shifted equation and its commutator bound

In the orthonormal frame each row of a Clifford block is isometric.
Consequently the principal symbol applied to the cutoff derivative
has a uniform bound independent of the block, sign and cutoff centre.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.Massive.Slice.Localization

open Sharp (X)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    {C₀ h η B : ℝ} {m : X → ℝ} {D : Block W}

omit [CompleteSpace W] in
theorem multiply_mem (hm : Continuous m) (hb : ∀ x, |m x| ≤ 1)
    {p : ℝ≥0∞} {U : L1Loc 2 ℂ W} (hU : MemLp U.repr p volume) :
    MemLp (multiply hm (.id ℂ W) U).repr p volume := by
  refine MemLp.of_le_mul (c := 1) hU
    (multiply hm (.id ℂ W) U).locallyIntegrable.aestronglyMeasurable ?_
  filter_upwards [multiply_ae hm (.id ℂ W) U] with x hx
  rw [hx,norm_smul,Real.norm_eq_abs,ContinuousLinearMap.id_apply]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

omit [CompleteSpace W] in
theorem Cutoff.mem {a : X} (K : Cutoff a B)
    {p : ℝ≥0∞} {U : L1Loc 2 ℂ W} (hU : MemLp U.repr p volume) :
    MemLp (multiply K.smooth.continuous (.id ℂ W) U).repr p volume :=
  multiply_mem K.smooth.continuous K.bound hU

theorem negative {U : L1Loc 2 ℂ W} (hU : MemLp U.repr 2 volume) :
    ∃ z : Hs (-(1/2)) 2 W, ‖z‖ ≤ (eLpNorm U.repr 2 volume).toReal ∧
      complexInjection (-(1/2)) z = L1Loc.injection U := by
  let g : L2Class 2 W := hU.toLp U.repr
  let w := (Hs.zeroEquiv 2 W).symm g
  have ha : -(1/2 : ℝ) ≤ 0 := by norm_num
  have he : Graph.physical le_rfl w = U := by
    refine L1Loc.ext ((Graph.physical_ae le_rfl w).trans ?_)
    rw [Hs.physical_zero,show Hs.zeroEquiv 2 W w = g from (Hs.zeroEquiv 2 W).apply_symm_apply g]
    exact hU.coeFn_toLp
  refine ⟨Hs.lower ha w,(Hs.norm_lower_le ha _).trans_eq ?_,?_⟩
  · exact ((Hs.zeroEquiv 2 W).symm.norm_map g).trans (Lp.norm_toLp _ _)
  · rw [← he,Graph.physical_as]
    refine Subtype.ext (funext fun φ => ?_)
    rw [complexInjection_apply,complexInjection_apply,Hs.action_lower]

variable [FiniteDimensional ℂ W]

theorem symbol_bound (P : Small C₀ h η) (hd : D.Clifford)
    (hm : ContDiff ℝ ∞ m) (hB : ∀ x, ‖fderiv ℝ m x‖ ≤ B)
    (U : L1Loc 2 ℂ W) (g : L2Class 2 W) (hg : U.repr =ᵐ[volume] g) :
    ∃ z : Hs (-(1/2)) 2 W, ‖z‖ ≤ 8*B*‖g‖ ∧
      complexInjection (-(1/2)) z = L1Loc.injection (symbol hm P.toPlane D U) := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let V := symbol hm P.toPlane D U
  have hv : ∀ᵐ x ∂volume, ‖V.repr x‖ ≤ 8*B * ‖g x‖ := by
    filter_upwards [symbol_ae hm P.toPlane D U,hg] with x hx he
    have hj (i : Fin 2) : ‖fderiv ℝ m x (P.e x i) • D.row i (g x)‖ ≤
        (B * 2) * ‖g x‖ := by
      rw [norm_smul,Graph.row_norm hd]
      have hq : ‖P.e x i‖ ≤ 2 :=
        le_of_sq_le_sq ((P.frame_column x i).trans (by norm_num)) (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (((fderiv ℝ m x).le_of_opNorm_le (hB x) _).trans (mul_le_mul_of_nonneg_left hq hb))
        (norm_nonneg _)
    change ‖(symbol hm P.toPlane D U).repr x‖ ≤ _
    rw [hx,he,Fin.sum_univ_two]
    exact (norm_add_le _ _).trans ((add_le_add (hj 0) (hj 1)).trans
      (by nlinarith only [mul_nonneg hb (norm_nonneg (g x))]))
  have hV := MemLp.of_le_mul (Lp.memLp g) V.locallyIntegrable.aestronglyMeasurable hv
  obtain ⟨z,hz,hz'⟩ := negative (U := V) hV
  refine ⟨z,hz.trans ?_,hz'⟩
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8*B),ofReal_norm,Lp.enorm_def]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hv 2

theorem product (P : Small C₀ h η) (hd : D.Clifford)
    (hm : ContDiff ℝ ∞ m) (hB : ∀ x, ‖fderiv ℝ m x‖ ≤ B)
    (U : L1Loc 2 ℂ W) (g : L2Class 2 W) (hg : U.repr =ᵐ[volume] g) (c : ℂ) :
    ∃ z : Hs (-(1/2)) 2 W, ‖z‖ ≤ 8*B*‖g‖ ∧
      D.weakExpr P.toPlane (multiply hm.continuous (.id ℂ W) U) +
        c • L1Loc.injection (multiply hm.continuous (.id ℂ W) U) =
      Hessian.scalar hm (D.weakExpr P.toPlane U + c • L1Loc.injection U) +
        complexInjection (-(1/2)) z := by
  obtain ⟨z,hz,hz'⟩ := symbol_bound P hd hm hB U g hg
  exact ⟨z,hz,(leibniz hm P.toPlane D U c).trans (congrArg (_ + ·) hz'.symm)⟩

end Curvature.Optical.Massive.Slice.Localization
