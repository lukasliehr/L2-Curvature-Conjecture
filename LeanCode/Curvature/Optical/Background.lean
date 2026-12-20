import Curvature.Optical.Background.Partials
import Curvature.Sobolev.Directional
import Curvature.Analysis.CurveIntegral
import Curvature.Geometry.LocalInverse
import Curvature.Wave.Background.Norms
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Calculus used in the characteristic flow

Remark 29.1 (`st:optical-a:background`) and Lemma 29.2
(`st:xb-031:picard-continuity`). Picard–Lindelöf uses subtype times and
nonnegative constants. The trajectory is a total representative with a
within derivative at every included endpoint.
-/

open Filter Metric Set
open scoped NNReal ContDiff Topology

namespace Curvature.Optical

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ}

/-- **Lemma 29.2**. The implication also holds on empty and singleton intervals. -/
theorem picard_continuity {α : ℝ → E}
    (h : ∀ t ∈ Icc a b, ∃ d, HasDerivWithinAt α d (Icc a b) t) :
    Continuous ((Icc a b).restrict α) :=
  continuousOn_iff_continuous_restrict.mp fun t ht => (h t ht).choose_spec.continuousWithinAt

theorem picard_exists [CompleteSpace E] {f : ℝ → E → E} {t₀ : Icc a b}
    {x₀ x : E} {r R L K : ℝ≥0}
    (h : IsPicardLindelof f t₀ x₀ R r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧ Continuous ((Icc a b).restrict α) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t := by
  obtain ⟨α, ha, hd⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt hx
  exact ⟨α, ha, picard_continuity (fun t ht => ⟨_, hd t ht⟩), hd⟩

theorem linear_calculus (L : F →L[ℝ] G) (k : ℕ∞ω) :
    ContDiff ℝ k L ∧ (∀ y, HasFDerivAt L L y) ∧
      ∀ (f : E → F) (D : E →L[ℝ] F) (x : E), HasFDerivAt f D x →
        HasFDerivAt (L ∘ f) (L.comp D) x :=
  ⟨L.contDiff, fun _ => L.hasFDerivAt, fun _ _ x h => L.hasFDerivAt.comp x h⟩

theorem analytic_permutation {f : E → F} {x : E} (h : ContDiffAt ℝ ω f x)
    {n : ℕ} (v : Fin n → E) (π : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℝ n f x (v ∘ π) = iteratedFDeriv ℝ n f x v :=
  h.iteratedFDeriv_comp_perm v π

theorem compact_iff_closed_bounded {X : Type*} [MetricSpace X] [ProperSpace X] (K : Set X) :
    IsCompact K ↔ IsClosed K ∧ Bornology.IsBounded K :=
  Metric.isCompact_iff_isClosed_bounded

theorem compact_extrema {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K) :
    (∃ x ∈ K, ∀ y ∈ K, f x ≤ f y) ∧ (∃ x ∈ K, ∀ y ∈ K, f y ≤ f x) := by
  obtain ⟨x, hx, hl⟩ := hK.exists_isMinOn hne hf
  obtain ⟨y, hy, hu⟩ := hK.exists_isMaxOn hne hf
  exact ⟨⟨x, hx, fun _ hz => hl hz⟩, ⟨y, hy, fun _ hz => hu hz⟩⟩

theorem symmetric_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (ha : A.IsSymm) :
    ∃ e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι),
      ∀ i, A.mulVec (e i).ofLp =
        (Matrix.isHermitian_iff_isSymm.mpr ha).eigenvalues i • (e i).ofLp :=
  ⟨_, (Matrix.isHermitian_iff_isSymm.mpr ha).mulVec_eigenvectorBasis⟩

theorem interval_preconnected {I : Set ℝ} (hi : I.OrdConnected) :
    IsPreconnected I ∧ PreconnectedSpace I :=
  ⟨hi.isPreconnected, isPreconnected_iff_preconnectedSpace.mp hi.isPreconnected⟩

theorem disjoint_open_cover {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) (hc : univ ⊆ U ∪ V) :
    univ ⊆ U ∨ univ ⊆ V :=
  IsPreconnected.subset_or_subset hu hv hd hc isPreconnected_univ

theorem restrict_derivative {I J : Set ℝ} {f : ℝ → E} {v : E} {t : ℝ}
    (hf : HasDerivWithinAt f v I t) (h : J ⊆ I) : HasDerivWithinAt f v J t := hf.mono h

theorem equality_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f g : X → Y} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | f x = g x} := isClosed_eq hf hg

end Curvature.Optical
