import Curvature.Geometry.EuclideanComparison
import Curvature.Geometry.LocalInverse
import Curvature.Measure.CoordinateDensity
import Curvature.Optical.Section.Background.Integration
import Curvature.Optical.Section.ScaledCutoff
import Curvature.Optical.TimeLocalInverse

/-!
# Background results for sections of a null slab

Part 14, `st:short-null:retained-cuts:background`. This file has the geometric items (1),
(4) and (7). Items (3), (5) and (6) are in `Background.Integration`. Item (2) is
`Section.scaled_cutoff`, and the positive matrices of item (4) are
`CoordinateDensity.coordinate_density`.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Section.Background

local notation "X" n => EuclideanSpace ℝ (Fin n)

section Inversion

variable {d : ℕ}

/-- Item (1). A smooth map of an open subset of `ℝᵈ` with invertible derivative at `a` is a
smooth diffeomorphism between open neighbourhoods of `a` and of its image. -/
theorem local_inverse {O : Set (X d)} (hO : IsOpen O) {a : X d} (ha : a ∈ O)
    {f : (X d) → X d} (hf : ContDiffOn ℝ ∞ f O) (hi : (fderiv ℝ f a).IsInvertible) :
    HasSmoothLocalInverse ℝ ∞ f O a :=
  smoothLocalInverse_of_injective hO ha hf (by simp) hi.injective

/-- Item (1) in a time chart over a closed time interval, which may be a singleton. The
inverse preserves time and restricts to the closed interval. -/
theorem time_inverse {s t : ℝ} {W : Set (ℝ × X d)} {p : ℝ × X d} {F G : (ℝ × X d) → X d}
    (ho : IsOpen W) (hp : p ∈ W ∩ (Icc s t ×ˢ univ)) (hG : ContDiffOn ℝ ∞ G W)
    (he : EqOn G F (W ∩ (Icc s t ×ˢ univ)))
    (hi : (fderiv ℝ (fun x => G (p.1,x)) p.2).IsInvertible) :
    ∃ e : OpenPartialHomeomorph (ℝ × X d) (ℝ × X d),
      ⇑e = (fun q => (q.1,G q)) ∧ p ∈ e.source ∧ e.source ⊆ W ∧
      (p.1,F p) ∈ e.target ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ q ∈ e.target, (e.symm q).1 = q.1) ∧
      let U := e.source ∩ (Icc s t ×ˢ univ)
      let V := e.target ∩ (Icc s t ×ˢ univ)
      let P := fun q : ℝ × X d => (q.1,F q)
      EqOn e P U ∧ Graph.AmbientSmooth U V P ∧ Graph.AmbientSmooth V U e.symm ∧
        InvOn e.symm P U V :=
  time_local_inverse ho hp hG he hi

end Inversion

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

/-- Item (4). The density in a chart is `√|det h|` with the coordinate Gram matrix `h`, for
a nondegenerate metric of any signature. -/
theorem chart_volume {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M]
    [BorelSpace M] [SecondCountableTopology M] {g : BilinearField I M} (hg : SmoothMetric I g)
    (χ : MetricCoordinates I M) :
    let D := fun y => ENNReal.ofReal √|(Chart.gram (χ.form g y) b.toBasis).det|
    (∀ A : Set M, MeasurableSet A → A ⊆ χ.target →
      hg.volumeMeasure b A = ∫⁻ y in χ.invFun '' A, D y) ∧
    ∀ f : M → ℝ≥0∞, Measurable f → Function.support f ⊆ χ.target →
      ∫⁻ p, f p ∂hg.volumeMeasure b = ∫⁻ y in χ.source, f (χ.toFun y) * D y :=
  ⟨fun _ hA hs => hg.volumeMeasure_chart b χ hA hs,
    fun _ hf hs => hg.lintegral_volumeMeasure b χ hf hs⟩

/-- Item (4) for an embedded submanifold with nondegenerate induced metric. The measure on
the ambient space evaluates a Borel set at its intersection with the submanifold, and the
empty submanifold has the zero measure. Its chart densities are those of `chart_volume`. -/
theorem submanifold_volume {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {g : BilinearField 𝓘(ℝ,F) N} (hg : SmoothMetric 𝓘(ℝ,F) g) (S : Set N) [ChartedSpace E S]
    [IsManifold 𝓘(ℝ,E) ∞ S]
    (hj : IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (Subtype.val : S → N))
    (hn : ∀ p, Function.Injective (inducedField 𝓘(ℝ,E) 𝓘(ℝ,F) (Subtype.val : S → N) g p)) :
    ∃ hh : SmoothMetric 𝓘(ℝ,E) (inducedField 𝓘(ℝ,E) 𝓘(ℝ,F) (Subtype.val : S → N) g),
      (∀ A : Set N, MeasurableSet A →
        (hh.volumeMeasure b).map Subtype.val A = hh.volumeMeasure b (Subtype.val ⁻¹' A)) ∧
      (S = ∅ → hh.volumeMeasure b = 0 ∧ (hh.volumeMeasure b).map Subtype.val = 0) :=
  ⟨smooth_embedded_metric hg hj hn, (smooth_embedded_metric hg hj hn).submanifold_pushforward b S⟩

/-- Item (4), the Cauchy–Schwarz inequality over either field. -/
theorem cauchy_schwarz {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (u v : V) : ‖inner 𝕜 u v‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v

end Density

section Distance

open CoordinateDensity (Comparable form metric_on)

variable {d : ℕ} {C : ℝ} {h : BilinearField (𝓡 d) (X d)} (hh : IsRiemannian (𝓡 d) h)

/-- Item (7). The distance is the infimum of the lengths of piecewise `C¹` paths, with
speed zero assigned at the subdivision points. It is complete and comparable to the
Euclidean distance. -/
theorem distance_comparison (hC : 1 ≤ C) (hb : Comparable h C) :
    (∀ x y : X d, hh.dist x y = ⨅ P : IsRiemannian.Admissible (X d) x y,
      ∫ t in Icc (0 : ℝ) 1, hh.cutSpeed P t) ∧
    (∀ (x y : X d) (P : IsRiemannian.Admissible (X d) x y) (i : ℕ), i ≤ P.n →
      hh.cutSpeed P (P.cut i) = 0) ∧
    (∀ x y : X d, (√C)⁻¹ * ‖x-y‖ ≤ hh.dist x y ∧ hh.dist x y ≤ √C * ‖x-y‖) ∧
    hh.SequentiallyComplete ∧ @CompleteSpace (X d) hh.metric.toUniformSpace := by
  refine ⟨hh.dist_eq_iInf_length, fun _ _ P i hi => hh.cutSpeed_zero P hi, ?_⟩
  rw [← Real.sqrt_inv]
  exact hh.metric_comparison (inv_pos.mpr (zero_lt_one.trans_le hC))
    ((inv_le_one_of_one_le₀ hC).trans hC) hb

/-- The bilinear form `(u,v) ↦ uᵢ vⱼ`. -/
def entry (i j : Fin d) : Chart.Form (X d) :=
  (EuclideanSpace.proj i : (X d) →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : (X d) →L[ℝ] ℝ)

theorem entry_apply (i j : Fin d) (u v : X d) : entry i j u v = u i * v j := rfl

theorem entry_bound (i j : Fin d) (u v : X d) : ‖entry i j u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [entry_apply, norm_mul]
  exact mul_le_mul (PiLp.norm_apply_le u i) (PiLp.norm_apply_le v j) (norm_nonneg _)
    (norm_nonneg _)

/-- Item (7). Smooth symmetric coefficients give a smooth symmetric field of forms. -/
theorem entries_smooth {H : Fin d → Fin d → (X d) → ℝ} (hs : ∀ i j, ContDiff ℝ ∞ (H i j))
    (hm : ∀ i j x, H i j x = H j i x) :
    ContDiff ℝ ∞ (fun x => ∑ i, ∑ j, H i j x • entry i j) ∧
    ∀ x u v : X d, (∑ i, ∑ j, H i j x • entry i j) u v = (∑ i, ∑ j, H i j x • entry i j) v u := by
  refine ⟨ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hs i j).smul_const _,
    fun x u v => ?_⟩
  simp only [_root_.sum_apply, _root_.smul_apply, entry_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hm j i]; ring

include hh in
/-- Item (7). A smooth metric is the sum of its smooth entries times the elementary forms,
so it is a smooth symmetric field in the operator norm. -/
theorem metric_entries :
    (∀ i j, ContDiff ℝ ∞ fun x => CoordinateDensity.matrix h x i j) ∧
    (∀ i j x, CoordinateDensity.matrix h x i j = CoordinateDensity.matrix h x j i) ∧
    (∀ x, form h x = ∑ i, ∑ j, CoordinateDensity.matrix h x i j • entry i j) ∧
    ContDiff ℝ ∞ (form h) ∧ ∀ x u v, form h x u v = form h x v u := by
  have hf : ContDiff ℝ ∞ (form h) := contDiffOn_univ.mp (metric_on hh).smooth
  have hs (i j : Fin d) (x : X d) :
      CoordinateDensity.matrix h x i j = CoordinateDensity.matrix h x j i := by
    rw [CoordinateDensity.matrix_apply, CoordinateDensity.matrix_apply]
    exact hh.symm _ _ _
  refine ⟨fun i j => ?_, hs, fun x => ?_, hf, fun x => hh.symm x⟩
  · simp only [CoordinateDensity.matrix, Chart.gram_apply]
    exact (hf.clm_apply contDiff_const).clm_apply contDiff_const
  · ext u v
    have hu (w : X d) : w = ∑ i, w i • EuclideanSpace.single i (1:ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w).symm
    conv_lhs => rw [hu u, hu v]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, entry_apply, smul_eq_mul,
      CoordinateDensity.matrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change v j * (u i * h x _ _) = h x _ _ * (u i * v j)
    ring

end Distance

end Curvature.Optical.Section.Background
