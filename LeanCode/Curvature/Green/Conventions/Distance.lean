import Curvature.Geometry.Distance
import Curvature.Harmonic.Chart

/-!
# Connected distance, path length and convergence off compact sets

Definition `st:green:conventions` (2). The one-sided velocities are
computed on the closed pieces. Changing any of the finitely many
endpoint speeds leaves the length unchanged.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

variable [IsManifold I ∞ M] {g : BilinearField I M} (hg : IsRiemannian I g)
    {x y : M} (P : IsRiemannian.Admissible X x y)

theorem speed_bound {i : ℕ} (hi : i < P.n) :
    ∃ C : ℝ, ∀ t ∈ Icc (P.cut i) (P.cut (i+1)),
      hg.speedWithin P.curve (Icc (P.cut i) (P.cut (i+1))) t ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn_speedWithin (P.step i hi) (P.smooth i hi))
  exact ⟨C,fun t ht => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hC t ht)⟩

theorem length_endpoints (v : ℝ → ℝ)
    (he : ∀ t ∈ Icc (0:ℝ) 1, t ∉ P.cuts → v t = hg.speed P.curve t) :
    IntegrableOn v (Icc 0 1) ∧ (∫ t in Icc (0:ℝ) 1, v t) = hg.length P := by
  have hn : ∀ᵐ t : ℝ ∂volume, t ∉ P.cuts := by
    rw [ae_iff]
    simpa using P.cuts.finite_toSet.countable.measure_zero volume
  have ha : v =ᵐ[volume.restrict (Icc 0 1)] hg.cutSpeed P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hn,
      ae_restrict_of_ae (hg.cutSpeed_ae P)] with t ht ht' hs
    exact (he t ht ht').trans hs.symm
  exact ⟨(hg.integrableOn_cutSpeed P).congr ha.symm,integral_congr_ae ha⟩

omit [IsManifold I ∞ M] in
def LocallyLipschitzInCharts (O : Set M) (f : M → ℝ) : Prop :=
  ∀ x ∈ O, ∃ χ ∈ maximalAtlas I ∞ M, x ∈ χ.source ∧ χ.source ⊆ O ∧
    ∃ C : ℝ≥0, LipschitzOnWith C (f ∘ χ.symm) χ.target

omit [IsManifold I ∞ M] [ChartedSpace X M] in
theorem cocompact_iff (f : M → ℝ) (c : ℝ) :
    Tendsto f (cocompact M) (𝓝 c) ↔
      ∀ η > 0, ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, |f x - c| < η := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq,Filter.Eventually,Filter.mem_cocompact]
  exact forall_congr' fun η => forall_congr' fun _ => exists_congr fun _ =>
    and_congr_right fun _ => ⟨fun h x hx => h hx,fun h x hx => h x hx⟩

variable [T2Space M] [PreconnectedSpace M]

theorem ball_eq (x : M) (r : ℝ) : hg.spatialBall x r = {y | hg.dist x y < r} :=
  hg.spatialBall_connected x r

theorem closedBall_eq (x : M) (r : ℝ) :
    Harmonic.closedBall hg x r = {y | hg.dist x y ≤ r} := by
  ext y
  change (0 ≤ r ∧ hg.edist x y ≤ ENNReal.ofReal r) ↔ (hg.edist x y).toReal ≤ r
  exact ⟨fun h => ENNReal.toReal_le_of_le_ofReal h.1 h.2,fun h =>
    ⟨ENNReal.toReal_nonneg.trans h,(ENNReal.le_ofReal_iff_toReal_le
      (hg.finite_edist x y) (ENNReal.toReal_nonneg.trans h)).mpr h⟩⟩

def MetricLipschitz (L : ℝ) (f : M → ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * hg.dist x y

theorem metricLipschitz_iff (L : ℝ) (f : M → ℝ) :
    letI : MetricSpace M := hg.metric
    MetricLipschitz hg L f ↔ ∃ hL : 0 ≤ L, LipschitzWith ⟨L,hL⟩ f := by
  letI : MetricSpace M := hg.metric
  constructor
  · rintro ⟨hL,hf⟩
    refine ⟨hL,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.dist_eq]
    exact hf _ _
  · rintro ⟨hL,hf⟩
    refine ⟨hL,fun x y => ?_⟩
    rw [← Real.dist_eq]
    exact hf.dist_le_mul x y

end Curvature.Green
