import Curvature.Registration.StripData.Basic
import Curvature.Harmonic.LimitNotation.Charts

/-!
# The chart on the terminal physical leaf

For Lemma 125.11 (`st:fd188-1:strip`) the chart y is centred at q.
Divide by four in its target and then use the terminal identification.
The two form identities are the actual matching assumptions.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Harmonic.LimitNotation (rescaledChart rescaledChart_atlas)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {K v₀ : ℝ} (W : StripWindow K v₀) (R : UnitSlab true)

/-- The given matching map on exactly the patch of the unit ball. -/
def quarter (y : OpenPartialHomeomorph (W.Original W.b) X) : StripCap W R :=
  ((rescaledChart y (show (0:ℝ) < 4 by norm_num)).symm.restrOpen
    (ball 0 (1/4)) isOpen_ball).symm.transHomeomorph R.ι.toHomeomorph

structure StripChart (q : W.Original W.b) (y : OpenPartialHomeomorph (W.Original W.b) X) : Prop where
  center : q ∈ y.source
  origin : y q = 0
  smooth : y ∈ maximalAtlas S ∞ (W.Original W.b)
  covers : ball 0 1 ⊆ y.target
  first : ∀ x ∈ (quarter W R y).source, inducedField S S (quarter W R y)
    (R.γ (UnitTime.zero true)) x = ((W.r^2)⁻¹ • W.g₀ W.b) x
  second : ∀ x ∈ (quarter W R y).source, inducedField S S (quarter W R y)
    (R.k (UnitTime.zero true)) x = (W.r⁻¹ • W.k₀ W.b) x

namespace StripChart

variable {W R} {q : W.Original W.b} {y : OpenPartialHomeomorph (W.Original W.b) X}
    (H : StripChart W R q y)

theorem quarter_apply (x : W.Original W.b) :
    quarter W R y x = R.ι ((4:ℝ)⁻¹ • y x) := rfl
theorem quarter_inverse (u : R.Slice (UnitTime.zero true)) :
    (quarter W R y).symm u = y.symm ((4:ℝ) • R.ι.symm u) := rfl

theorem source :
    (quarter W R y).source = y.source ∩ y ⁻¹' ball 0 1 := by
  ext x
  change ((x ∈ y.source ∧ (4:ℝ)⁻¹ • y x ∈ univ) ∧ (4:ℝ)⁻¹ • y x ∈ ball 0 (1/4)) ↔
    x ∈ y.source ∧ y x ∈ ball 0 1
  simp only [mem_univ,and_true,mem_ball_zero_iff,norm_smul,Real.norm_eq_abs]
  norm_num

include H

theorem target (x : X) (hx : ‖x‖ < 1/4) : R.ι x ∈ (quarter W R y).target := by
  change (R.ι.symm (R.ι x) ∈ univ ∧ (4:ℝ) • R.ι.symm (R.ι x) ∈ y.target) ∧
    R.ι.symm (R.ι x) ∈ ball 0 (1/4)
  rw [R.ι.symm_apply_apply]
  refine ⟨⟨mem_univ _,H.covers (mem_ball_zero_iff.mpr ?_)⟩,mem_ball_zero_iff.mpr hx⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith

theorem patch (p : FamilyParameters) : StripPatch W p R q (quarter W R y) := by
  let e := rescaledChart y (show (0:ℝ) < 4 by norm_num)
  have he : e ∈ maximalAtlas S ∞ (W.Original W.b) :=
    rescaledChart_atlas (by norm_num) H.smooth
  refine ⟨?_,?_,?_,?_,H.first,H.second,?_⟩
  · rw [source]
    exact ⟨H.center,by simp [H.origin]⟩
  · rw [quarter_apply,H.origin,smul_zero]
  · exact R.ι.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun _ h => h.1)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp R.ι.symm.contMDiff.contMDiffOn
      (fun _ h => h.1)
  · intro x hx
    apply H.target
    exact (mem_closedBall_zero_iff.mp hx).trans_lt
      ((lt_add_of_lt_of_nonneg p.radii.2.2.2.2.2.1 p.α_pos.le).trans p.chart_margin)

theorem match_cover (p : FamilyParameters) :
    ∀ x ∈ closedBall (0:X) (p.R₀+p.θ), R.ι x ∈ (quarter W R y).target :=
  fun x hx => H.target x ((mem_closedBall_zero_iff.mp hx).trans_lt p.chart_margin)

end StripChart
end Curvature.Registration
