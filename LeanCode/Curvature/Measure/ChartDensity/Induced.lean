import Curvature.Measure.ChartDensity.Euclidean
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Induced metric on a submanifold

Part 4, Lemma 19.22 (`st:fm021-2:chart-density`), and Part 6, Proposition
30.9 (`sc:coarea:volume`), part (v). The tangent map is applied in both
slots, including when the source has smaller dimension. On boundaryless
manifolds smoothness gives all the needed ambient representatives.
-/

open Filter MeasureTheory Set Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Curvature

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N] {j : M → N} {g : BilinearField J N}

/-- In a boundaryless source chart the representative is defined on
an open set already. No extension principle is needed. -/
theorem chartExtensions_of_smooth [I.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]
    (hj : ContMDiff I J ∞ j) : HasChartExtensions I J j := by
  intro p a b hp hq
  let X := extChartAt I a
  let Y := extChartAt J b
  let W := X.target ∩ X.symm ⁻¹' (j ⁻¹' Y.source)
  have hc : ContMDiffOn 𝓘(ℝ, E) I ∞ X.symm X.target := contMDiffOn_extChartAt_symm _
  have hd : ContMDiffOn J 𝓘(ℝ, F) ∞ Y Y.source := by
    unfold Y
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hw : IsOpen W := hc.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target _) ((isOpen_extChartAt_source _).preimage hj.continuous)
  have hmem : X p ∈ W := ⟨X.map_source hp, by
    simp only [mem_preimage, X.left_inv hp]; exact hq⟩
  have hreg : ContDiffOn ℝ ∞ (Y ∘ j ∘ X.symm) W :=
    contMDiffOn_iff_contDiffOn.mp
      (hd.comp (hj.comp_contMDiffOn (hc.mono inter_subset_left)) inter_subset_right)
  refine ⟨Y ∘ j ∘ X.symm, W, hw, hmem, hreg, ?_, ?_⟩
  · intro z hz h
    have hh : j (X.symm (X z)) ∈ Y.source := h.2
    rwa [X.left_inv hz] at hh
  · intro z hz _
    change Y (j (X.symm (X z))) = Y (j z)
    rw [X.left_inv hz]

variable [FiniteDimensional ℝ E]

/-- Pullback of a bilinear field by the full geometric differential. -/
def inducedField (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (j : M → N) (g : BilinearField J N) : BilinearField I M :=
  fun p ↦ pullForm (E := E) (mfderiv I J j p) (g (j p))

theorem inducedField_apply (p : M) (u v : TangentSpace I p) :
    inducedField I J j g p u v = g (j p) (mfderiv I J j p u) (mfderiv I J j p v) := rfl

/-- An induced positive form is nondegenerate. -/
theorem inducedField_nondegenerate_of_positive
    (hpos : ∀ p u, u ≠ 0 → 0 < g p u u) (hinj : ∀ p, Function.Injective (mfderiv I J j p))
    (p : M) : Function.Injective (inducedField I J j g p) := by
  intro v w h
  by_contra hvw
  have hn : mfderiv I J j p (v - w) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (fun he ↦ hvw (hinj p he))
  have hp : 0 < inducedField I J j g p (v - w) (v - w) := hpos _ _ hn
  rw [map_sub (inducedField I J j g p), h, sub_self, zero_apply] at hp
  exact lt_irrefl _ hp

variable [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold J 1 N]

/-- Smooth pullback in every source chart. The ambient metric can have
either signature. Only nondegeneracy of the actual pullback is needed. -/
theorem smooth_inducedField (hg : SmoothMetric J g) (hj : MDifferentiable I J j)
    (he : HasChartExtensions I J j)
    (hnd : ∀ p, Function.Injective (inducedField I J j g p)) :
    SmoothMetric I (inducedField I J j g) := by
  refine ⟨fun p u v ↦ hg.symm _ _ _, hnd, ?_⟩
  intro p a hp i k
  obtain ⟨G, V, hG⟩ := hg.local_extension (j p) (j p) (mem_extChartAt_source _)
  obtain ⟨f, W, hF⟩ := he p a (j p) hp hG.source
  let O := W ∩ f ⁻¹' V
  have ho : IsOpen O := hF.smooth.continuousOn.isOpen_inter_preimage hF.isOpen hG.metric.isOpen
  have hx : extChartAt I a p ∈ O := by
    refine ⟨hF.mem, ?_⟩
    rw [mem_preimage, hF.agrees p hp hF.mem]
    exact hG.mem
  let D := fderiv ℝ f
  let b := finBasis ℝ E
  let u := fun y ↦ G (f y) (D y (b i)) (D y (b k))
  have hd : ContDiffOn ℝ ∞ D O :=
    (hF.smooth.fderiv_of_isOpen hF.isOpen (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).mono inter_subset_left
  have hgf : ContDiffOn ℝ ∞ (G ∘ f) O :=
    hG.metric.smooth.comp (hF.smooth.mono inter_subset_left) inter_subset_right
  have hu : ContDiffOn ℝ ∞ u O :=
    (hgf.clm_apply (hd.clm_apply contDiffOn_const)).clm_apply (hd.clm_apply contDiffOn_const)
  refine ⟨O, u, ho, hx, hu, ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (extChartAt I a).surjOn hy.1
  have hw := hy.2.1
  have hz' := hF.mapsTo z hz hw
  have hv : extChartAt J (j p) (j z) ∈ V := by
    rw [← hF.agrees z hz hw]
    exact hy.2.2
  have hD (r : E) : D (extChartAt I a z) r =
      chartD J (j p) (j z) (mfderiv I J j z ((chartD I a z).inverse r)) := by
    have h := hF.deriv hz hw (hj z) ((chartD I a z).inverse r)
    rw [(chartD_invertible I hz).self_apply_inverse] at h
    exact h
  unfold u
  dsimp only
  rw [hF.agrees z hz hw, hD, hD, hG.eval hz' hv, chartMetric_apply,
    (extChartAt I a).left_inv hz]
  rfl

end Curvature
