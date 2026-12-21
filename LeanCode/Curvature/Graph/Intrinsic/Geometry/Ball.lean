import Curvature.Graph.Labels.Basic
import Curvature.Geometry.BallVolume
import Curvature.Geometry.VolumeRatio

/-!
# A uniform lower volume in a buffered label chart

Restrict the original chart to the small Euclidean ball about the
given coordinate. Straight segments there have intrinsic length at
most half of the requested radius. Integrate the lower density over
that entire coordinate ball, keeping the given centre.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Graph.Intrinsic.Geometry
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working extended)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]

def scale (r K : ℝ) := min (r/32) (1/(2*√K))

def lower (r K : ℝ) := (√K)⁻¹ ^ 3 * (4*π/3) * scale r K ^ 3

theorem scale_pos {r K : ℝ} (hr : 0 < r) (hK : 0 < K) : 0 < scale r K := by
  unfold scale
  positivity

theorem lower_pos {r K : ℝ} (hr : 0 < r) (hK : 0 < K) : 0 < lower r K := by
  have hh := scale_pos hr hK
  unfold lower
  positivity

theorem scale_bound {r K s : ℝ} (hK : 0 < K) (hs : 0 < s) :
    √K * (scale r K * s) ≤ s/2 := by
  have hp := Real.sqrt_pos.mpr hK
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le) hp.le).trans_eq ?_
  field_simp

variable [IsManifold I ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {g : BilinearField I Y} (hg : IsRiemannian I g)
    {c : OpenPartialHomeomorph Y X} {p : Y} {r K s : ℝ}

theorem chart_ball (hc : c ∈ maximalAtlas I ∞ Y) (hp : p ∈ c.source)
    (hr : 0 < r) (hK : 1 ≤ K) (hs : 0 < s)
    (ht : ball (c p) (scale r K * s) ⊆ c.target)
    (hb : ∀ x ∈ ball (c p) (scale r K * s), ∀ v,
      K⁻¹ * ‖v‖^2 ≤ Atlas.coefficients c g x v v ∧
        Atlas.coefficients c g x v v ≤ K * ‖v‖^2) :
    ENNReal.ofReal (lower r K * s^3) ≤ volumeMeasure hg (hg.spatialBall p s) := by
  let W := ball (c p) (scale r K * s)
  let ψ := (c.symm.restrOpen W isOpen_ball).symm
  have ha : ψ ∈ maximalAtlas I ∞ Y := by
    refine (mem_maximalAtlas_iff_contMDiffOn _).mpr ?_
    exact ⟨(contMDiffOn_of_mem_maximalAtlas hc).mono (fun _ hx => hx.1),
      (contMDiffOn_symm_of_mem_maximalAtlas hc).mono (fun _ hx => hx.1)⟩
  have he : ψ.target = W := inter_eq_right.mpr ht
  have hc' : Harmonic.Comparison g ψ K := fun y hy => hb y hy.2
  have hk := zero_lt_one.trans_le hK
  have hd := scale_pos hr hk
  have hm : ψ.source ⊆ hg.spatialBall p s := by
    intro q hq
    have hu : c q ∈ W := hq.2
    have hp' : c p ∈ W := mem_ball_self (mul_pos hd hs)
    have hh := Harmonic.lifted_segment hg ha hk.le (fun y hy v => (hc' y hy v).2)
      (c p) (c q - c p) (fun t ht => by
        rw [he]
        exact (convex_ball (c p) _).add_smul_sub_mem hp' hu ht)
    change hg.edist (c.symm (c p)) (c.symm (c p+(c q-c p))) ≤ _ at hh
    rw [add_sub_cancel,c.left_inv hp,c.left_inv hq.1] at hh
    refine hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_)
    exact (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hu).le (Real.sqrt_nonneg K)).trans_lt
      ((scale_bound hk hs).trans_lt (half_lt_self hs))
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let d := (MetricCoordinates.fromAtlas ha).density b g
  have hv : volumeMeasure hg ψ.source = ∫⁻ y in ψ.target, ENNReal.ofReal (d y) := by
    rw [Harmonic.volumeMeasure,hg.volumeMeasure_chart _ (MetricCoordinates.fromAtlas ha)
      ψ.open_source.measurableSet Subset.rfl]
    change (∫⁻ y in ψ '' ψ.source, ENNReal.ofReal (d y)) = _
    rw [ψ.image_source_eq_target]
  refine le_trans ?_ (measure_mono hm)
  rw [hv]
  have hl := setLIntegral_mono' (μ := volume) ψ.open_target.measurableSet
    (fun y hy => ENNReal.ofReal_le_ofReal (Harmonic.density_bounds hg ha hK hc' y hy).1)
  refine le_trans (le_of_eq ?_) hl
  rw [setLIntegral_const,he]
  unfold W lower
  rw [EuclideanSpace.volume_ball_fin_three,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

end Curvature.Graph.Intrinsic.Geometry
