import Curvature.Calculus.LocalCutoffs
import Curvature.Green.Ends
import Curvature.Harmonic.ChartBounds.Coordinates
import Curvature.Weighted.Spaces

/-!
# Fixed asymptotically Euclidean atlases

The geometry in `st:weighted-elliptic-b:AE-class` and the potential in
`st:weighted-elliptic-b:mixed-setting`. The decay norm uses the full
component matrix, with the Frobenius norm on the real target.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

/-- The fixed radial cutoff used on the ends. -/
def χ (x : X) := 1 - LocalCutoffs.cutoff (5/4) 2 x

theorem cutoff : ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
    (∀ x, ‖x‖ ≤ 5/4 → χ x = 0) ∧ (∀ x, 2 ≤ ‖x‖ → χ x = 1) := by
  obtain ⟨hd,hb,ho,_⟩ := LocalCutoffs.radial (V := X) (a := 5/4) (b := 2)
    (by norm_num) (by norm_num)
  refine ⟨contDiff_const.sub hd, fun x =>
    ⟨sub_nonneg.mpr (hb x).2,sub_le_self _ (hb x).1⟩, ?_, ?_⟩
  · intro x hx
    have he : LocalCutoffs.cutoff (5/4) 2 x = 1 :=
      ho (by rwa [Metric.mem_closedBall,dist_zero_right])
    rw [χ,he,sub_self]
  · intro x hx
    rw [χ,LocalCutoffs.vanish x (by linarith) (by norm_num),sub_zero]

theorem finite_iSup {J : Type*} [Fintype J] {u : J → ℝ≥0∞}
    (hu : ∀ j, u j < ⊤) : (⨆ j, u j) < ⊤ := by
  refine lt_of_le_of_lt (b := ∑ j, u j) (iSup_le fun j => ?_)
    (ENNReal.sum_lt_top.mpr fun j _ => hu j)
  exact Finset.single_le_sum (f := u) (fun _ _ => zero_le) (Finset.mem_univ _)

/-- End charts and core charts have distinct tags even when the two counts agree. -/
structure CoreAtlas (M : Type*) [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] [ConnectedSpace M] [T2Space M] [SecondCountableTopology M] where
  ne : ℕ
  nc : ℕ
  count : 1 ≤ ne
  R₀ : ℝ
  radius : 1 ≤ R₀
  ends : Fin ne → OpenPartialHomeomorph M X
  end_atlas : ∀ i, ends i ∈ maximalAtlas I ∞ M
  end_target : ∀ i, (ends i).target = (exterior R₀ : Set X)
  separated : Pairwise fun i j => Disjoint (closure (ends i).source) (closure (ends j).source)
  complement : IsCompact (⋃ i, (ends i).source)ᶜ
  cores : Fin nc → OpenPartialHomeomorph M X
  core_atlas : ∀ i, cores i ∈ maximalAtlas I ∞ M
  core_target : ∀ i, (cores i).target = Metric.ball 0 3
  extension : ∀ i, ∃ c ∈ maximalAtlas I ∞ M,
    closure (cores i).source ⊆ c.source ∧ Metric.closedBall 0 3 ⊆ c.target ∧
    EqOn c (cores i) (cores i).source
  cover : Green.endCore ends (4*R₀) ⊆
    ⋃ i, (cores i).source ∩ (cores i) ⁻¹' Metric.ball 0 1
  ζ : Fin ne ⊕ Fin nc → M → ℝ
  smooth : ∀ q, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ζ q)
  range : ∀ q p, ζ q p ∈ Icc (0:ℝ) 1
  partition : ∀ p, ∑ q, ζ q p = 1
  end_support : ∀ i, tsupport (ζ (.inl i)) ⊆ (ends i).source
  plateau : ∀ i, ∀ p ∈ Green.endTail (ends i) (2*R₀), ζ (.inl i) p = 1
  core_support : ∀ i, tsupport (ζ (.inr i)) ⊆
    (cores i).source ∩ (cores i) ⁻¹' Metric.ball 0 2
  w : M → ℝ
  w_smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ w
  w_one : ∀ p, 1 ≤ w p
  w_end : ∀ i x, 2*R₀ ≤ ‖x‖ → w ((ends i).symm x) = weight x

/-- The same partition and charts can be used for different metrics. -/
structure AtlasData (hg : IsRiemannian I g) extends CoreAtlas M where
  Λ : ℝ
  one : 1 ≤ Λ
  end_comparison : ∀ i, Green.Comparison g (ends i) (ends i).source Λ
  core_comparison : ∀ i, Green.Comparison g (cores i) (cores i).source Λ
  decay : (∑ i, weightedNorm (exterior R₀) 2 (-1/2)
    (fun x => Harmonic.metricMatrix (ends i) g x - 1)) < ⊤

namespace CoreAtlas
variable (A : CoreAtlas M)

abbrev Index := Fin A.ne ⊕ Fin A.nc

def chart : A.Index → OpenPartialHomeomorph M X := Sum.elim A.ends A.cores

theorem atlas (q : A.Index) : A.chart q ∈ maximalAtlas I ∞ M := by
  cases q with
  | inl i => exact A.end_atlas i
  | inr i => exact A.core_atlas i

theorem support_source (q : A.Index) : tsupport (A.ζ q) ⊆ (A.chart q).source := by
  cases q with
  | inl i => exact A.end_support i
  | inr i => exact (A.core_support i).trans inter_subset_left

end CoreAtlas

namespace AtlasData
variable (A : AtlasData hg)

theorem comparison (q : A.Index) : Green.Comparison g (A.chart q) (A.chart q).source A.Λ := by
  cases q with
  | inl i => exact A.end_comparison i
  | inr i => exact A.core_comparison i

def Qg := ∑ i, weightedNorm (exterior A.R₀) 2 (-1/2)
  (fun x => Harmonic.metricMatrix (A.ends i) g x - 1)

theorem Qg_finite : A.Qg < ⊤ := A.decay

/-- Euclidean length in all three coordinate slots. -/
def Dg (q : A.Index) (x : X) : ℝ :=
  Real.sqrt (∑ i, ‖RicciCoordinates.part i (Harmonic.metricMatrix (A.chart q) g) x‖ ^ 2)

def Gc : ℝ≥0∞ :=
  ⨆ j, ⨆ x ∈ Metric.ball (0:X) 2, ENNReal.ofReal (A.Dg (.inr j) x)

def Ge : ℝ≥0∞ :=
  ⨆ i, ⨆ x ∈ (exterior (2*A.R₀) : Set X), ENNReal.ofReal (A.Dg (.inl i) x)

def Bg := A.Ge + A.Gc

theorem Dg_continuous (q : A.Index) : ContinuousOn (A.Dg q) (A.chart q).target := by
  have h := Harmonic.metricMatrix_two hg (A.atlas q)
  exact (continuousOn_finsetSum _ fun i _ =>
    (h.part_regular i).continuousOn.norm.pow 2).sqrt

theorem Gc_finite : A.Gc < ⊤ := by
  unfold Gc
  refine finite_iSup fun j => ?_
  have hsub : Metric.closedBall (0:X) 2 ⊆ (A.chart (.inr j)).target :=
    (Metric.closedBall_subset_ball (by norm_num : (2:ℝ) < 3)).trans (A.core_target j).symm.subset
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:X) 2).bddAbove_image
    ((A.Dg_continuous (.inr j)).mono hsub)
  refine lt_of_le_of_lt (b := ENNReal.ofReal B) ?_ ENNReal.ofReal_lt_top
  exact iSup_le fun x => iSup_le fun hx =>
    ENNReal.ofReal_le_ofReal (hB ⟨x,Metric.ball_subset_closedBall hx,rfl⟩)

variable [MeasurableSpace M] [BorelSpace M]

abbrev μ (_A : AtlasData hg) : Measure M := Harmonic.volumeMeasure hg

structure Mixed (V : M → ℝ) : Prop where
  finite : A.Ge < ⊤
  smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ V
  nonneg : ∀ p, 0 ≤ V p
  weighted : MemLp (fun p => A.w p * V p) 2 (Harmonic.volumeMeasure hg)
  fourth : MemLp V 4 (Harmonic.volumeMeasure hg)

theorem Mixed.Bg_finite {A : AtlasData hg} {V : M → ℝ} (h : A.Mixed V) : A.Bg < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨h.finite,A.Gc_finite⟩

end AtlasData
end Curvature.Weighted.Elliptic
