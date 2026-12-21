import Curvature.Registration.Family.Fields
import Curvature.Registration.Family.Physical.Vacuum
import Curvature.Registration.Strip.Chart
import Curvature.Registration.TerminalCover
import Curvature.Terminal.Cap

/-!
# A single harmonic cap of a comparison family

Definition 125.5(i) (`st:fm188-1:family`). The smallness condition
uses the larger harmonic patch at scale r/4. The two forms pulled
back by the matching map are at scale r. The reference witness is a
function of the selected joined pair and the supplied signed input.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Registration.Family

open Harmonic (X metricMatrix laplacian)
open Harmonic.LimitNotation (rescaled_metric)
open Extension.Classical (Choices Setup ReferenceData matrixField)
open TerminalCover (patch)
open Atlas (coefficients)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    (W : StripWindow K v₀) (A : SignedReference s cStar Cext M η)
attribute [local instance] Temporal.Space.leaf_countable

abbrev ChartAt := OpenPartialHomeomorph (W.Original W.b) X
abbrev firstForm := (W.harmonicScale^2)⁻¹ • (W.dev.datum W.b).g
abbrev secondForm := W.harmonicScale⁻¹ • (W.dev.datum W.b).k

/-- Component sum and observer norm at the harmonic scale, before
registration. The terminal datum is on the original leaf. -/
def capSize (y : ChartAt W) (u : ℝ) :=
  Terminal.size (metricMatrix y (firstForm W)) (metricMatrix y (secondForm W)) u 0 +
    Terminal.ambientSize W.harmonicCap y 0 u

structure Cap (q : W.Original W.b) (y : ChartAt W) where
  data : ReferenceData s
  weighted : (joined data).size ≤ ENNReal.ofReal (cStar * η)
  target : closedBall (0:X) 4 ⊆ y.target
  harmonic : ∀ i : Fin 3, ∀ x ∈ y.source,
    laplacian (rescaled_metric (W.dev.datum W.b).metric W.harmonicScale_pos)
      (fun z => y z i) x = 0
  comparison : ∀ x ∈ ball (0:X) 4, ∀ v : X,
    (1/2) * ‖v‖^2 ≤ coefficients y (firstForm W) x v v ∧
      coefficients y (firstForm W) x v v ≤ 2 * ‖v‖^2
  small : capSize W y 4 ≤ ENNReal.ofReal η
  input_first : EqOn (matrixField data.input.g) (metricMatrix y (firstForm W)) (ball 0 1)
  input_second : EqOn (matrixField data.input.k) (metricMatrix y (secondForm W)) (ball 0 1)
  matching : StripChart W (A.pair data weighted).minus.R q y

namespace Cap

variable {W A} {q : W.Original W.b} {y : ChartAt W} (H : Cap W A q y)

abbrev pair := A.pair H.data H.weighted
abbrev B := H.pair.minus
abbrev R := H.B.R
abbrev ψ := quarter W H.R y

theorem valid : H.pair.plus.For H.data ∧ H.B.For H.data := A.pair_valid _ _
def reference : ReferenceSlab H.data true (2*M) η := H.B.referenceSlab H.valid.2 A.comparison A.size
theorem reference_eq : H.reference.R = H.R := rfl
theorem reference_phases : H.reference.phases = H.B.phases := rfl

theorem source : H.ψ.source = patch y 1 := StripChart.source

theorem target_eq : H.ψ.target = H.R.ι '' ball 0 (1/4) := by
  ext p
  constructor
  · intro hp
    exact ⟨H.R.ι.symm p,hp.2,H.R.ι.apply_symm_apply p⟩
  · rintro ⟨x,hx,rfl⟩
    exact H.matching.target _ (mem_ball_zero_iff.mp hx)

theorem label (x : W.Original W.b) : H.R.P (H.ψ x).val = (4:ℝ)⁻¹ • y x := by
  rw [← H.R.inverse_label (UnitTime.zero true),H.R.label_zero]
  exact H.R.ι.symm_apply_apply _

theorem evaluate (x : X) : H.ψ.symm (H.R.ι x) = y.symm ((4:ℝ) • x) := by
  change (quarter W H.R y).symm _ = _
  rw [StripChart.quarter_inverse,H.R.ι.symm_apply_apply]

theorem patch_eq {r : ℝ} (hr : 4*r ≤ 1) :
    (H.ψ.symm ∘ H.R.ι) '' ball (0:X) r = patch y (4*r) := by
  rw [TerminalCover.patch_eq ((ball_subset_ball hr).trans H.matching.covers)]
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(4:ℝ) • x,mem_ball_zero_iff.mpr ?_,(H.evaluate x).symm⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) (by norm_num)
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(4:ℝ)⁻¹ • x,mem_ball_zero_iff.mpr ?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4⁻¹)]
      linarith [mem_ball_zero_iff.mp hx]
    · rw [Function.comp_apply,H.evaluate,smul_inv_smul₀ (by norm_num : (4:ℝ) ≠ 0)]

private theorem datum_mono (D : MaximalData) (r : ℝ) (hr : 0 < r)
    {χ : OpenPartialHomeomorph D.M X} (hh : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ D.M)
    (ht : closedBall (0:X) 4 ⊆ χ.target) :
    Terminal.size (metricMatrix χ ((r^2)⁻¹ • D.g)) (metricMatrix χ (r⁻¹ • D.k)) 3 0 ≤
      Terminal.size (metricMatrix χ ((r^2)⁻¹ • D.g)) (metricMatrix χ (r⁻¹ • D.k)) 4 0 :=
  Terminal.Cap.size_mono (by norm_num) χ.open_target ht
    (Harmonic.smooth_metricMatrix (rescaled_metric D.metric hr) hh)
    (Terminal.Cap.scaled_second_smooth D hh) 0

include H in
theorem small_three : capSize W y 3 ≤ ENNReal.ofReal η := by
  refine le_trans (add_le_add ?_ ?_) H.small
  · exact datum_mono (W.dev.datum W.b) W.harmonicScale W.harmonicScale_pos
      H.matching.smooth H.target
  · exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _
      (TerminalCover.patch_mono (by norm_num)))

theorem terminal_size (r : ℝ) :
    Terminal.Xsize W.harmonicCap y 0 r + Terminal.ambientSize W.harmonicCap y 0 r =
      capSize W y r := by
  unfold Terminal.Xsize Terminal.metric Terminal.second
  rw [W.harmonic_forms.1,W.harmonic_forms.2]
  rfl

end Cap
end Curvature.Registration.Family
