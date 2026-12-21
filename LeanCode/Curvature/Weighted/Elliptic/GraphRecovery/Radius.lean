import Curvature.Weighted.Elliptic.GraphRecovery.Metric
import Curvature.Analysis.CalderonZygmund.Localization
import Curvature.Analysis.CalderonZygmund.Frozen.Root

/-!
# Freezing the inverse metric

Choose the radius in each chart using only the parameters of the
fixed atlas, the comparison bound and the bound on metric gradients.
The resulting estimate applies at every centre whose small ball
intersects the fixed support.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.MetricChange (jac changed)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Curvature.Elliptic.CZ.Localization (ε ε_pos)
open Curvature.Elliptic.CZ.Frozen (Data)

namespace GraphRecovery

theorem segment_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {r L : ℝ} {x y : X} (hL : 0 ≤ L)
    (hd : ∀ z ∈ Metric.ball y r, DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ Metric.ball y r, ∀ v, ‖fderiv ℝ f z v‖ ≤ L * ‖v‖) (hx : x ∈ Metric.ball y r) :
    ‖f x - f y‖ ≤ L * r := by
  have hr := (Metric.nonempty_ball.mp ⟨x,hx⟩)
  have he := (convex_ball y r).norm_image_sub_le_of_norm_fderiv_le hd
    (fun z hz => ContinuousLinearMap.opNorm_le_bound _ hL (hb z hz)) (Metric.mem_ball_self hr) hx
  exact he.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hx).le hL)

end GraphRecovery

namespace CoreAtlas
variable (A : CoreAtlas M) (q : A.Index) {Λ : ℝ} (B : ℝ≥0∞)

def freezeRadius (Λ : ℝ) (B : ℝ≥0∞) := min (A.collarRadius q / 8)
  (ε 4 Λ⁻¹ Λ / (4 * Λ ^ 2 * (1 + A.nearCost q Λ B)))

theorem near_nonneg (hΛ : 1 ≤ Λ) : 0 ≤ A.nearCost q Λ B :=
  ENNReal.toReal_nonneg.trans (A.nearCost_ge q hΛ B)

theorem freeze_pos (hΛ : 1 ≤ Λ) : 0 < A.freezeRadius q Λ B := by
  have hl := one_pos.trans_le hΛ
  have hp := A.collar_pos q
  have hn := A.near_nonneg q B hΛ
  exact lt_min (by positivity) (div_pos (ε_pos (inv_pos.mpr hl) _ _) (by positivity))

theorem small_oscillation (hΛ : 1 ≤ Λ) :
    (Λ ^ 2 * A.nearCost q Λ B) * (2 * A.freezeRadius q Λ B) ≤ ε 4 Λ⁻¹ Λ := by
  have hl := one_pos.trans_le hΛ
  have hp := A.freeze_pos q B hΛ
  have hn := A.near_nonneg q B hΛ
  have h : A.freezeRadius q Λ B ≤ ε 4 Λ⁻¹ Λ / (4 * Λ ^ 2 * (1 + A.nearCost q Λ B)) :=
    min_le_right _ _
  refine le_trans ?_ ((le_div_iff₀ (by positivity)).mp h)
  nlinarith [mul_nonneg (sq_nonneg Λ) hn,mul_nonneg (sq_nonneg Λ) hp.le,
    mul_nonneg (mul_nonneg (sq_nonneg Λ) hn) hp.le]

theorem freeze_outer_subset {y : X}
    (hy : (Metric.ball y (A.freezeRadius q Λ B) ∩ A.zone q).Nonempty) :
    Metric.ball y (2*A.freezeRadius q Λ B) ⊆ A.near q := by
  obtain ⟨z,hz,hz'⟩ := hy
  intro x hx
  refine Metric.mem_thickening_iff.mpr ⟨z,hz',(dist_triangle x y z).trans_lt ?_⟩
  have hs : A.freezeRadius q Λ B ≤ A.collarRadius q / 8 := min_le_left _ _
  rw [Metric.mem_ball] at hx hz
  rw [dist_comm y z]
  linarith [A.collar_pos q]

end CoreAtlas

namespace AtlasData
variable (A : AtlasData hg) (q : A.Index)

theorem freeze {y : X} {B : ℝ≥0∞} (hb : B < ⊤) (hle : A.Bg ≤ B)
    (hy : (Metric.ball y (A.freezeRadius q A.Λ B) ∩ A.zone q).Nonempty) :
    let O := Metric.ball y (2*A.freezeRadius q A.Λ B)
    Data (A.inverseField q y) A.Λ⁻¹ A.Λ ∧
    AEStronglyMeasurable (A.inverseField q) (volume.restrict O) ∧
    eLpNorm (fun x => A.inverseField q x - A.inverseField q y) ⊤ (volume.restrict O)
      ≤ ENNReal.ofReal (ε 4 A.Λ⁻¹ A.Λ) := by
  intro O
  have hr := A.freeze_pos q B A.one
  have ho : O ⊆ A.near q := A.freeze_outer_subset q B hy
  have hs := ho.trans (A.near_target q)
  have hc := (A.inverse_regular q).continuousOn.mono hs
  refine ⟨⟨inv_pos.mpr (one_pos.trans_le A.one),Recovery.order A.one,
    A.inverse_spectral q (hs (Metric.mem_ball_self (by positivity)))⟩,
    hc.aestronglyMeasurable Metric.isOpen_ball.measurableSet,?_⟩
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [ae_restrict_mem (show MeasurableSet O from Metric.isOpen_ball.measurableSet)]
    with x hx
  have hd (z) (hz : z ∈ O) : DifferentiableAt ℝ (A.inverseField q) z :=
    ((A.inverse_regular q).contDiffAt ((A.chart q).open_target.mem_nhds (hs hz))).differentiableAt
      (by norm_num)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((GraphRecovery.segment_bound
    (mul_nonneg (sq_nonneg _) (A.near_nonneg q B A.one)) hd
    (fun z hz => A.inverse_gradient q hb hle (ho hz)) hx).trans (A.small_oscillation q B A.one))

end AtlasData
end Curvature.Weighted.Elliptic
