import Curvature.Registration.Prefix.Trace.GraphConnection
import Curvature.Registration.Prefix.Trace.Directions
import Curvature.Registration.Prefix.Trace.Absorption
import Curvature.Registration.Prefix.Jets.Norms
import Curvature.Registration.Prefix.GraphSobolev

/-!
# Graph input controlled by two physical jets

For `jet:trace`, bound the two derivative norms by the same
product, interpolate the value, then absorb the resulting fourth
norm. The numerical factor is uniform in the higher prefix order,
the window length, the member and the solution.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Model)
open SpatialCap (times)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
namespace JetTrace

def baseCost (F : FamilyConstants) (j : ℕ) :=
  rankCost F j + 2 * arrayCost j * speed F * rankCost F j

def coefficientCost (F : FamilyConstants) (M : ℝ) (j : ℕ) :=
  2 * arrayCost j * speed F * slots j * graphFactor F M

def factor (F : FamilyConstants) (M : ℝ) (j : ℕ) :=
  cost (baseCost F j) (coefficientCost F M j) (rankCost F j) (GraphSobolev.constant F)

theorem baseCost_pos (F : FamilyConstants) (j : ℕ) : 0 < baseCost F j := by
  have := arrayCost_pos j
  have := speed_pos F
  have := rankCost_pos F j
  unfold baseCost
  positivity

theorem coefficientCost_pos (F : FamilyConstants) {M : ℝ} (hM : 1 ≤ M) (j : ℕ) :
    0 < coefficientCost F M j := by
  have := arrayCost_pos j
  have := speed_pos F
  have := slots_pos j
  have := graphFactor_pos F hM
  unfold coefficientCost
  positivity

theorem factor_pos (F : FamilyConstants) (M : ℝ) (j : ℕ) : 0 < factor F M j :=
  (mul_pos (by norm_num : (0:ℝ) < 2) (baseCost_pos F j)).trans_le (le_max_left _ _)

theorem scaled {x : X → ℝ} {μ : Measure X} (c : ℝ) (hc : 0 ≤ c) :
    eLpNorm (c • x) 2 μ = ENNReal.ofReal c * eLpNorm x 2 μ := by
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg hc]

theorem assemble {F : FamilyConstants} {M : ℝ} (hM : 1 ≤ M) (j : ℕ) (J V : ℝ≥0∞) :
    let T := ENNReal.ofReal (arrayCost j) *
      (ENNReal.ofReal (speed F) * (ENNReal.ofReal (rankCost F j) * J +
        ENNReal.ofReal (slots j) * (ENNReal.ofReal (graphFactor F M) * V)))
    ENNReal.ofReal (rankCost F j) * J + T + T =
      ENNReal.ofReal (baseCost F j)*J + ENNReal.ofReal (coefficientCost F M j)*V := by
  intro T
  have := speed_pos F
  have := arrayCost_pos j
  have := slots_pos j
  have := graphFactor_pos F hM
  have := rankCost_pos F j
  unfold baseCost coefficientCost T
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  repeat rw [ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_ofNat]
  ring

end JetTrace

namespace Family.Base

open JetTrace
open ScalarRegion.Energy (rootSize)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Family.Base W F A)
variable {q j : ℕ}

theorem graph_measurable {f : X → ℝ} (hf : ContinuousOn f I.cut.B) :
    AEStronglyMeasurable f I.cut.graphVolume :=
  (hf.aestronglyMeasurable (μ := volume) measurableSet_ball).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem value_measurable (q : ℕ) :
    AEStronglyMeasurable (I.jetValue q) I.cut.graphVolume := by
  apply I.graph_measurable
  have hc : ContinuousOn I.graphPoint I.cut.B :=
    fun _ hx => (I.graph_mdifferentiable hx).continuousAt.continuousWithinAt
  apply ContinuousOn.sqrt
  exact continuousOn_finsetSum _ fun i _ =>
    (((I.cap.R.w_smooth q i).mdifferentiable.continuous).comp_continuousOn hc).pow 2

theorem graphA_measurable : AEStronglyMeasurable I.graphA I.cut.graphVolume :=
  I.graph_measurable ((I.cap.R.continuous_length I.cap.R.C.A fun i j k =>
    (I.cap.R.C.smooth_A i j k).mdifferentiable.continuous).comp_continuousOn
    (fun _ hx => (I.graph_mdifferentiable hx).continuousAt.continuousWithinAt))

theorem value_bound (hj : q+1 ≤ j) :
    eLpNorm (I.jetValue q) 2 I.cut.graphVolume ≤
      ENNReal.ofReal (rankCost F j) * I.J (q+1) := by
  have hh : eLpNorm (I.jetValue q) 2 I.cut.graphVolume ≤
      eLpNorm (rankCost F j • I.physicalLength q) 2 I.cut.graphVolume := by
    refine eLpNorm_mono_ae_real (I.trace_ae.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ I.jetValue q x from Real.sqrt_nonneg _)]
    exact I.jetValue_le hx (Nat.le_of_succ_le hj)
  rw [scaled _ (rankCost_pos _ _).le] at hh
  exact hh.trans (mul_le_mul_right ((I.physical_bound q).trans le_self_add) _)

theorem slope_bound (j q : ℕ) :
    eLpNorm (I.slopeBound j q) 2 I.cut.graphVolume ≤
      ENNReal.ofReal (speed F) * (ENNReal.ofReal (rankCost F j) * I.J (q+1) +
        ENNReal.ofReal (slots j) * (ENNReal.ofReal (graphFactor F M) *
          eLpNorm (I.jetValue q) 4 I.cut.graphVolume)) := by
  let μ := I.cut.graphVolume
  have hA : eLpNorm I.graphA 4 μ ≤ ENNReal.ofReal (graphFactor F M) :=
    I.graph_connection_four.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
      (graphFactor_pos F A.comparison).le I.size.2))
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hs : eLpNorm (I.graphA • I.jetValue q) 2 μ ≤
      ENNReal.ofReal (graphFactor F M) * eLpNorm (I.jetValue q) 4 μ :=
    (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) (I.value_measurable q)
      I.graphA_measurable).trans (mul_le_mul_left hA _)
  let u := rankCost F j • I.physicalLength (q+1)
  let v := slots j • (I.graphA • I.jetValue q)
  have hu : AEStronglyMeasurable u μ :=
    (I.graph_measurable (I.physical_continuous _)).const_smul _
  have hv : AEStronglyMeasurable v μ :=
    (I.graphA_measurable.smul (I.value_measurable q)).const_smul _
  change eLpNorm (speed F • (u+v)) 2 μ ≤ _
  rw [scaled _ (speed_pos _).le]
  apply mul_le_mul_right
  refine (eLpNorm_add_le hu hv (by norm_num)).trans ?_
  unfold u v
  rw [scaled _ (rankCost_pos _ _).le,scaled _ (slots_pos _).le]
  exact add_le_add (mul_le_mul_right ((I.physical_bound _).trans le_add_self) _)
    (mul_le_mul_right hs _)

theorem pre_bound (hd : I.SlopeEstimate j q) (hj : q+1 ≤ j) :
    I.jetInput (q+1) ≤ ENNReal.ofReal (baseCost F j)*I.J (q+1) +
      ENNReal.ofReal (coefficientCost F M j)*eLpNorm (I.jetValue q) 4 I.cut.graphVolume := by
  have h (f : X → ℝ) (hf : ∀ x ∈ I.cut.B, √(f x) ≤ arrayCost j * I.slopeBound j q x) :
      rootSize I.cut.graphVolume f ≤ ENNReal.ofReal (arrayCost j) *
        eLpNorm (I.slopeBound j q) 2 I.cut.graphVolume := by
    rw [← scaled _ (arrayCost_pos _).le]
    exact eLpNorm_mono_ae_real (I.trace_ae.mono fun x hx =>
      (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hf x hx))
  rw [← assemble A.comparison]
  unfold jetInput inputNorm
  have hb := mul_le_mul_right (I.slope_bound j q) (ENNReal.ofReal (arrayCost j))
  exact add_le_add (add_le_add (I.value_bound hj)
    ((h _ fun _ hx => I.tangent_size hd hx hj).trans hb))
    ((h _ fun _ hx => I.transverse_size hd hx hj).trans hb)

theorem input_le_of_slope (hd : I.SlopeEstimate j q) (hj : q+1 ≤ j) :
    I.jetInput (q+1) ≤ ENNReal.ofReal (factor F M j) * I.J (q+1) := by
  have hz := I.input_finite (I.cap.R.w q) (I.cap.R.w_smooth q)
  refine absorb_ennreal (baseCost_pos F j).le (coefficientCost_pos F A.comparison j).le
    (rankCost_pos _ _).le (GraphSobolev.constant_pos F).le hz (I.J_finite _) (I.pre_bound hd hj) ?_
  exact (interpolate (I.value_measurable q)).trans
    (mul_le_mul' (I.value_bound hj) (pow_le_pow_left₀ zero_le
      (I.graph_sobolev (I.cap.R.w q) (I.cap.R.w_smooth q)) 3))

end Family.Base
end Curvature.Registration
