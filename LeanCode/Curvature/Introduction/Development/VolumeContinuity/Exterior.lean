import Curvature.Introduction.Development.CoreBalls.Ratio
import Curvature.Introduction.Development.CompactWindow
import Curvature.Introduction.Development.WindowMetric
import Curvature.Introduction.Development.ProperEnd
import Curvature.Introduction.Development.Setting
import Curvature.Geometry.IsometricPullbacks.Volume

/-!
# Exterior ball ratios on one compact window of the clock

For `st:fd208-1:volume-continuity`, metric closeness on the end gives a
lower volume ratio near the Euclidean one at every radius through one.
A compact set of labels contains all exceptional centres throughout
the time neighbourhood, even at an attained endpoint.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature
open Harmonic (X volumeMeasure)
open volumeRadius
open Weighted (exterior)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem volumeRadius.exterior_lower {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold S ∞ N] [T2Space N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {g : BilinearField S N} (hg : IsRiemannian S g) (hc : hg.LengthComplete)
    (e : EndChart N) {α R : ℝ} (ha : 0 < α) (ha' : α < 1 / 2) (hR : 2 ≤ R)
    (hm : ∀ y ∈ exterior R, ∀ v, (1-α)^2 * ‖v‖^2 ≤ Atlas.coefficients e.chart g y v v ∧
      Atlas.coefficients e.chart g y v v ≤ (1+α)^2 * ‖v‖^2)
    {x : N} (hx : x ∈ Green.endTail e.chart (R+4)) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    ((1-α)/(1+α))^3 * (4*π/3) ≤ ballRatio hg x r := by
  have hh (y : X) (hy : y ∈ closedBall (0:X) 3) : y + e.chart x ∈ exterior R := by
    have hu : R+4 < ‖e.chart x‖ := hx.2
    have hv := mem_closedBall_zero_iff.mp hy
    have hb : ‖e.chart x‖ ≤ ‖y + e.chart x‖ + ‖y‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (y + e.chart x) y
    change R < ‖y + e.chart x‖
    linarith
  have hd := translated_lower hg hc e.atlas hx.1 (by norm_num : (0:ℝ) < 3)
    (by linarith : 0 < 1-α) (by linarith : 1-α ≤ 1+α) (fun y hy =>
      ⟨by rw [e.target]; exact (show (1:ℝ) < R by linarith).trans (hh y hy),
        hm _ (hh y hy)⟩) hr
  rwa [min_eq_left (by linarith : (1:ℝ) ≤ (1-α)*3),one_pow,mul_one] at hd

namespace Development
open Temporal (Leaf)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem label_complete (s : J) : (d.product.riemannian d.space s).LengthComplete :=
  (IsometricPullback.complete_iff (d.slice s) (d.product.riemannian d.space s)
    (d.space.slab.slice_metric s) (d.product.metric_pullback d.space s).symm).mpr (d.complete s)

variable [MeasurableSpace M] [BorelSpace M]

local instance countable_ratio_level (s : J) : SecondCountableTopology (Leaf J.toDomain t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem label_radius (s : J) :
    volumeRadius (d.product.riemannian d.space s) 1 = d.radius s :=
  IsometricPullback.volumeRadius_eq (d.slice s) (d.product.riemannian d.space s)
    (d.space.slab.slice_metric s) (d.product.metric_pullback d.space s).symm 1

theorem label_ballRatio (s : J) (x : D.M) (r : ℝ) :
    ballRatio (d.product.riemannian d.space s) x r =
      ballRatio (d.space.slab.slice_metric s) (d.slice s x) r := by
  rw [ballRatio,ballRatio]
  exact congrArg (fun z : ℝ≥0∞ => z.toReal / r^3)
    (IsometricPullback.volume_ball (d.slice s) (d.product.riemannian d.space s)
      (d.space.slab.slice_metric s) (d.product.metric_pullback d.space s).symm b₀ x r)

theorem exterior_ratios (ha : d.Admissible) (s : J)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1 / 2) :
    ∃ C : Set D.M, IsCompact C ∧ ∀ᶠ u in 𝓝 s, ∀ x ∉ C, ∀ r ∈ Ioc (0:ℝ) 1,
      ((1-α)/(1+α))^3 * (4*π/3) ≤ ballRatio (d.product.riemannian d.space u) x r := by
  obtain ⟨U,hs,A,hA⟩ := ha s
  obtain ⟨B,hb,ho,hc,hn⟩ := Time.Forward.compact_window U.isOpen hs
  obtain ⟨_,_,_,hm⟩ := hA.window_metric hb hc
  obtain ⟨R,hR,ht⟩ := hm α hα hα'
  obtain ⟨C,hC,hW⟩ := d.proper_end_window hA hb ho hc (by linarith : 1 < R+4)
  refine ⟨C,hC,?_⟩
  filter_upwards [hn] with u hu
  intro x hx r hr
  rw [d.label_ballRatio]
  exact exterior_lower (d.space.slab.slice_metric u) (d.complete u)
    (A.slice (inclusion hb ⟨u,hu⟩)) hα hα' hR (ht ⟨u,hu⟩) (hW ⟨u,hu⟩ x hx) hr

end Development
end Curvature
