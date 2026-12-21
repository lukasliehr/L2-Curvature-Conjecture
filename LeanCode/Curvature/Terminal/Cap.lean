import Curvature.Terminal.Cap.Small

/-!
# A uniform harmonic cap for the selected extension

Lemma 125.6 (`st:fd188-1:cap-data`). The radius is chosen before
the maximal datum, its centre, and the continuous scale parameter.
-/

open Filter MeasureTheory Metric Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Cap

open Harmonic (X metricMatrix volumeMeasure ricci)
open Harmonic.Buffered (nabla)
open Harmonic.SmallBalls (radius radius_pos small_balls)
open Harmonic.LimitNotation (rescaled_metric)
open Extension.Classical (Choices Setup ReferenceData)

universe u

variable {c : Choices} (S : Setup c) {cStar Cext K v η : ℝ}

def low (D : MaximalData) :=
  eLpNorm (fun z => D.metric.tensorNorm (nabla D.metric D.k z)) 2 (volumeMeasure D.metric) +
    eLpNorm (fun z => D.metric.tensorNorm (Tensor.ofFormField D.k z)) 4 (volumeMeasure D.metric) ^ 2 +
    eLpNorm (fun z => D.metric.tensorNorm (ricci D.metric z)) 2 (volumeMeasure D.metric)

theorem cap_data (hc : 0 < cStar) (_hC : 1 ≤ Cext) (hK : 0 ≤ K) (hv : 0 < v)
    (hη : η ∈ Ioc (0:ℝ) 1) :
    ∃ rₕ ∈ Ioc (0:ℝ) 1, ∀ D : MaximalData.{u}, ENNReal.ofReal v ≤ volumeRadius D.metric 1 →
      low D ≤ ENNReal.ofReal (11*K) → ∀ (q : D.M) (r : ℝ), 0 < r → r ≤ rₕ →
        ∃ (χ : OpenPartialHomeomorph D.M X) (Z : ReferenceData S), Patch S cStar η D q r χ Z := by
  have hδ := tolerance_pos S hc Cext hη.1
  have hP : 0 ≤ 11*K := by positivity
  have hu := radius_pos hP hv hδ (by norm_num : (0:ℝ) < 40)
  refine ⟨min 1 (radius (11*K) hv hδ 40), ⟨lt_min zero_lt_one hu, min_le_left _ _⟩, ?_⟩
  intro D hvol hsize q r hr hl
  obtain ⟨χ,hχ⟩ := small_balls hP hv hδ (by norm_num : (4:ℝ) ≤ 40) D.metric D.regular
    D.complete hvol (by
      rw [Harmonic.ricciSize, Measure.restrict_univ, add_assoc, add_comm]
      exact hsize) q hr (hl.trans (min_le_right _ _))
  exact ⟨χ,select S D hc Cext hη.1 hχ⟩

local instance : InnerProductSpace ℝ Block := Harmonic.InteriorHessian.frobeniusInner 3

theorem size_mono {R u : ℝ} (hu : u ≤ R) {U : Set X} (ho : IsOpen U)
    (ht : closedBall (0:X) R ⊆ U) {G B : X → Block} (hg : ContDiffOn ℝ ∞ G U)
    (hb : ContDiffOn ℝ ∞ B U) (s : ℕ) :
    size G B u s ≤ size G B R s := by
  unfold size
  refine add_le_add (H_mono hu ho ht (fun i => ?_) _) (H_mono hu ho ht (fun i => ?_) _)
  · exact (Weighted.coordinate Weighted.Anchored.matrixBasis i).contDiff.comp_contDiffOn
      (hg.sub (contDiffOn_const (c := (1 : Block))))
  · exact (Weighted.coordinate Weighted.Anchored.matrixBasis i).contDiff.comp_contDiffOn hb

theorem Patch.restrict {S : Setup c} {D : MaximalData} {q : D.M} {r : ℝ}
    {χ : OpenPartialHomeomorph D.M X} {Z : ReferenceData S}
    (P : Patch S cStar η D q r χ Z) {u : ℝ} (hu : u ≤ 4) :
    size (metricMatrix χ ((r^2)⁻¹ • D.g)) (metricMatrix χ (r⁻¹ • D.k)) u 0 ≤
      ENNReal.ofReal (η/2) :=
  (size_mono hu χ.open_target
    ((closedBall_subset_closedBall (by norm_num : (4:ℝ) ≤ 40)).trans P.chart.target)
    (Harmonic.smooth_metricMatrix (rescaled_metric D.metric P.positive) P.chart.chart)
    (scaled_second_smooth D P.chart.chart) 0).trans P.small

end Curvature.Terminal.Cap
