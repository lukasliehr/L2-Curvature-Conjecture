import Curvature.Graph.Labels.End
import Curvature.Graph.Labels.Compact

/-!
# The same estimates on both label domains

Use the full gradient and all nine ordered Hessian entries. The
end and ball constants are chosen before the family member.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Labels
open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted (LocalSobolev hessian vol)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Sobolev (classicalGradient)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {v : Y → ℝ} {Λ δ : ℝ}

def size (U : Spaces.Patch) (δ : ℝ) (f : X → ℝ) :=
  eLpNorm f ⊤ U.μ + eLpNorm (classicalGradient f) ⊤ U.μ +
    eLpNorm (classicalGradient f) 3 U.μ + eLpNorm (classicalGradient f) 4 U.μ +
      U.size (1/2-δ) 2 (hessian U.D f)

theorem size_mono (i : Index S) {f : X → ℝ} (hf : LocalSobolev (extended S i) 2 f)
    (δ : ℝ) : size (patch S i) δ f ≤ size (larger S i) δ f := by
  have hm := Measure.restrict_mono_set (volume : Measure X) (working_sub S i)
  exact add_le_add (add_le_add (add_le_add (add_le_add (eLpNorm_mono_measure _ hm)
    (eLpNorm_mono_measure _ hm)) (eLpNorm_mono_measure _ hm))
    (eLpNorm_mono_measure _ hm)) (hessian_mono S i hf _)

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (D : JacobiData Y) (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0)

def secondCost := (selected_hessian S D hd).choose + (ENNReal.ofReal (√2) + 1)

theorem secondCost_finite : secondCost S D hd < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨(selected_hessian S D hd).choose_spec.1,by finiteness⟩

def estimateCost (Λ : ℝ) := D.core.classicalBudget D.Λ hd + supCost D hd Λ +
  gradCost D hd Λ 3 + gradCost D hd Λ 4 + secondCost S D hd

theorem estimateCost_finite (Λ : ℝ) : estimateCost S D hd Λ < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨D.core.classicalBudget_finite D.Λ hd,supCost_finite D hd Λ⟩,
      gradCost_finite D hd Λ 3⟩,gradCost_finite D hd Λ 4⟩,secondCost_finite S D hd⟩

variable {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ) (u : D.core.XSpace δ)

include he hr hd in
theorem larger_hessian (hg : IsRiemannian I g) (ha : v =ᵐ[volumeMeasure hg] D.core.reprX u)
    (i : Index S) : (larger S i).size (1/2-δ) 2 (hessian (extended S i) (read S i v)) ≤
      secondCost S D hd * ‖u‖ₑ := by
  cases i with
  | none => exact (end_hessian S D he hr hd u hg v ha).trans (mul_le_mul_left le_add_self _)
  | some j =>
    exact ((selected_hessian S D hd).choose_spec.2 j hg u v ha).trans
      (mul_le_mul_left le_self_add _)

include he hr hd d hc in
theorem chart_estimates (hv : ContMDiff I 𝓘(ℝ,ℝ) 1 v)
    (ha : v =ᵐ[volumeMeasure hg] D.core.reprX u) (i : Index S) :
    size (patch S i) δ (read S i v) ≤ size (larger S i) δ (read S i v) ∧
    size (larger S i) δ (read S i v) ≤ estimateCost S D hd Λ * ‖u‖ₑ := by
  have hl := local_in_chart D.core hg u ha (label_atlas S i) (extended_target S i)
  refine ⟨size_mono S i hl _,?_⟩
  have hm := Measure.restrict_mono_set (volume : Measure X) (extended_target S i)
  rw [size,estimateCost,add_mul,add_mul,add_mul,add_mul]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_)
    ((eLpNorm_mono_measure _ hm).trans (gradient_lp S D hd d hc u hv ha i 3 (by simp))))
    ((eLpNorm_mono_measure _ hm).trans (gradient_lp S D hd d hc u hv ha i 4 (by simp))))
    (larger_hessian S D he hr hd u hg ha i)
  · rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun x =>
      (le_iSup (fun y => ‖v y‖ₑ) ((label S i).symm x)).trans
        (le_self_add.trans (representative_bounds D hd d u hv ha).2))
  · rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound
      ((ae_restrict_mem (extended S i).isOpen.measurableSet).mono fun _ hx =>
        gradient_sup S D hd d hc u hv ha i (extended_target S i hx))

include he hr hd d in
theorem weighted_height (hv : ContMDiff I 𝓘(ℝ,ℝ) 1 v)
    (ha : v =ᵐ[volumeMeasure hg] D.core.reprX u) :
    eLpNorm ((larger S none).weighted (-δ) (read S none v)) ⊤ (larger S none).μ ≤
      D.core.lowBudget D.Λ hd * ‖u‖ₑ := by
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem (extended S none).isOpen.measurableSet] with x hx
  change ‖weight S none x ^ (-δ) • v ((label S none).symm x)‖ₑ ≤ _
  rw [← end_weight S D he hr hx,enorm_smul,Real.enorm_of_nonneg
    (Real.rpow_nonneg (D.core.w_pos _).le _)]
  exact (le_iSup (fun y => ENNReal.ofReal (D.core.w y ^ (-δ)) * ‖v y‖ₑ)
    ((label S none).symm x)).trans (representative_bounds D hd d u hv ha).1

end Curvature.Graph.Labels
