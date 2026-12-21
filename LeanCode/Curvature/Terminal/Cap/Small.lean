import Curvature.Terminal.Cap.Bounds
import Curvature.Terminal.Cap.Constraints

/-!
# Selection on a small harmonic chart

The same ordered norm bound supplies both the input to the extension
and the Cartesian component sum on the larger patch. The selected
fields agree with the original scaled forms even on the unit sphere.
-/

open Filter MeasureTheory Metric Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Cap

open Harmonic (X metricMatrix laplacian)
open Harmonic.SmallBalls (SmallChart)
open Harmonic.LimitNotation (rescaled_metric)
open Registration (joined)
open Extension.Classical (Choices Setup ReferenceData matrixField)

variable {c : Choices} (S : Setup c) (cStar η : ℝ)

/-- The chart is for the scale r in the lemma. For window registration,
this parameter will be one quarter of the registration radius. -/
structure Patch (D : MaximalData) (q : D.M) (r : ℝ)
    (χ : OpenPartialHomeomorph D.M X) (Z : ReferenceData S) : Prop where
  positive : 0 < r
  chart : Registration.TerminalCover.Chart D.metric q r χ
  harmonic : ∀ i : Fin 3, ∀ x ∈ χ.source,
    laplacian (rescaled_metric D.metric positive) (fun z => χ z i) x = 0
  small : size (metricMatrix χ ((r^2)⁻¹ • D.g)) (metricMatrix χ (r⁻¹ • D.k)) 4 0 ≤
    ENNReal.ofReal (η/2)
  input_metric : matrixField Z.input.g = metricMatrix χ ((r^2)⁻¹ • D.g)
  input_second : matrixField Z.input.k = metricMatrix χ (r⁻¹ • D.k)
  first : EqOn (matrixField Z.g) (metricMatrix χ ((r^2)⁻¹ • D.g)) (closedBall 0 1)
  second : EqOn (matrixField Z.k) (metricMatrix χ (r⁻¹ • D.k)) (closedBall 0 1)
  weighted : (joined Z).size ≤ ENNReal.ofReal (cStar * η)

variable {cStar η} (D : MaximalData) {r δ : ℝ} {hr : 0 < r} {q : D.M}
    {χ : OpenPartialHomeomorph D.M X}

theorem chart_norms (h : SmallChart D.metric D.k q hr δ 40 χ)
    (hb : closedBall (0:X) 1 ⊆ χ.target) :
    (data D hr h.chart hb).δ ≤ ENNReal.ofReal δ ∧
    size (metricMatrix χ ((r^2)⁻¹ • D.g)) (metricMatrix χ (r⁻¹ • D.k)) 4 0 ≤
      3 * ENNReal.ofReal δ := by
  have ht := ball_subset_closedBall.trans h.target
  have hg := ((Harmonic.smooth_metricMatrix (rescaled_metric D.metric hr) h.chart).sub
    (contDiffOn_const (c := (1 : Block)))).mono ht
  have hk := (scaled_second_smooth (r := r) D h.chart).mono ht
  have hf := h.size.trans_lt ENNReal.ofReal_lt_top
  have hm := le_self_add.trans_lt hf
  have hn := le_add_self.trans_lt hf
  rw [data_delta]
  constructor
  · exact (add_le_add (restriction hg hm (by norm_num : (1:ℝ) ≤ 40)).1
      (restriction hk hn (by norm_num : (1:ℝ) ≤ 40)).1).trans h.size
  · refine (add_le_add (restriction hg hm (by norm_num : (4:ℝ) ≤ 40)).2
      (restriction hk hn (by norm_num : (4:ℝ) ≤ 40)).2).trans ?_
    rw [← mul_add]
    exact mul_le_mul_right h.size _

theorem select (hc : 0 < cStar) (Cext : ℝ) (hη : 0 < η)
    (h : SmallChart D.metric D.k q hr (tolerance S cStar Cext η) 40 χ) :
    ∃ Z : ReferenceData S, Patch S cStar η D q r χ Z := by
  let hb := (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 40)).trans h.target
  obtain ⟨hl,hu,hs,_⟩ := tolerance_bounds S hc Cext hη
  obtain ⟨hδ,hg⟩ := chart_norms D h hb
  let Z : ReferenceData S :=
    ⟨data D hr h.chart hb, hδ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff S.δ_star_range.1).mpr hu)⟩
  have hw := selected_size S hc Cext hη Z hδ
  refine ⟨Z, hr, Registration.TerminalCover.Chart.of_small h (by linarith), h.harmonic,
    hg.trans ?_, data_metric D hr h.chart hb, data_second D hr h.chart hb, ?_, ?_,
    hw.trans (ENNReal.ofReal_le_ofReal (by linarith [mul_pos hc hη]))⟩
  · simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal hs
  · intro x hx
    exact (congrArg (fun z => Extension.Classical.entries z.val) (Z.agreement.1 hx)).trans
      (congrFun (data_metric D hr h.chart hb) x)
  · intro x hx
    exact (congrArg (fun z => Extension.Classical.entries z.val) (Z.agreement.2 hx)).trans
      (congrFun (data_second D hr h.chart hb) x)

end Curvature.Terminal.Cap
