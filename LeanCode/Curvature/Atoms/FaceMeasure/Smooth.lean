import Curvature.Atoms.FaceMeasure.Normal

/-!
# Smoothness of the normalized null generator

Lemma 105.1 (`st:fb156-1:face-measure`). In chart coordinates adjoin the
unit time normal to the tangent columns. The negative of the first dual
coordinate of this basis, raised with the inverse spacetime metric, gives
the same generator on every overlap, including in a boundary chart.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary
local notation "A" => 𝓡∂ 3

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]

private def columns (T : F) (D : E →L[ℝ] F) : (ℝ × E) →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight T + D.comp (ContinuousLinearMap.snd ℝ ℝ E)

include h

private theorem columns_spec {p q : M} {r : N}
    (hp : p ∈ (extChartAt A q).source) (hr : j p ∈ (extChartAt J r).source)
    (D : E →L[ℝ] F) (hd : ∀ v, D (chartD A q p v) = chartD J r (j p) (mfderiv A J j p v))
    (G : Chart.Form F)
    (hg : ∀ u v, G (chartD J r (j p) u) (chartD J r (j p) v) = g (j p) u v) :
    let T := chartD J r (j p) (normal J g t (j p))
    let P := columns T D
    P.IsInvertible ∧
      (G (chartD J r (j p) (h.L p))).comp P = -(ContinuousLinearMap.fst ℝ ℝ E) := by
  intro T P
  have he : (G (chartD J r (j p) (h.L p))).comp P = -(ContinuousLinearMap.fst ℝ ℝ E) := by
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨s, v⟩ := x
    obtain ⟨u, rfl⟩ := (chartD_invertible A hp).surjective v
    change G _ (s • T + D (chartD A q p u)) = -s
    dsimp only [T]
    rw [hd, map_add, map_smul, smul_eq_mul, hg, hg,
      h.pairing, h.orthogonal, mul_neg_one, add_zero]
  have hi : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨s, v⟩ hv
    have hs : s = 0 := by
      have hh := DFunLike.congr_fun he (s, v)
      rw [ContinuousLinearMap.comp_apply, hv, map_zero] at hh
      exact neg_eq_zero.mp hh.symm
    subst s
    obtain ⟨u, rfl⟩ := (chartD_invertible A hp).surjective v
    change (0 : ℝ) • T + D (chartD A q p u) = 0 at hv
    rw [zero_smul, zero_add, hd] at hv
    have hu := (map_eq_zero_iff _ (h.immersion p)).mp
      ((map_eq_zero_iff _ (chartD_invertible J hr).injective).mp hv)
    rw [hu, map_zero]
    rfl
  have hn : finrank ℝ (ℝ × E) = finrank ℝ F := by
    rw [finrank_prod, h.dim]
    norm_num [E]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := P.toLinearMap) hn).mp hi
  exact ⟨⟨(LinearEquiv.ofBijective P.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩, he⟩

/-- Smooth local component extensions in each pair of extended charts. -/
theorem generator_extension (p q : M) (r : N)
    (hp : p ∈ (extChartAt A q).source) (hr : j p ∈ (extChartAt J r).source) :
    ∃ (Y : E → F) (U : Set E), IsOpen U ∧ extChartAt A q p ∈ U ∧ ContDiffOn ℝ ∞ Y U ∧
      ∀ z ∈ (extChartAt A q).source, extChartAt A q z ∈ U →
        Y (extChartAt A q z) = chartD J r (j z) (h.L z) := by
  letI := FiniteDimensional.complete ℝ F
  obtain ⟨f, U, hf⟩ := h.extensions p q r hp hr
  obtain ⟨G, V, hg⟩ := h.metric.toSmoothMetric.local_extension (j p) r hr
  obtain ⟨T, W, ht⟩ := h.metric.toSmoothMetric.smooth_normal h.clock h.timelike (j p) r hr
  let P := fun y => columns (T (f y)) (fderiv ℝ f y)
  let O := U ∩ f ⁻¹' (V ∩ W)
  have ho : IsOpen O := hf.smooth.continuousOn.isOpen_inter_preimage hf.isOpen
    (hg.metric.isOpen.inter ht.isOpen)
  have hpO : extChartAt A q p ∈ O := by
    refine ⟨hf.mem, ?_⟩
    rw [mem_preimage, hf.agrees _ hp hf.mem]
    exact ⟨hg.mem, ht.mem⟩
  have hP : ContDiffOn ℝ ∞ P O := by
    have h₁ : ContDiffOn ℝ ∞ (fun y => T (f y)) O :=
      ht.smooth.comp (hf.smooth.mono inter_subset_left) (fun _ hz => hz.2.2)
    have h₂ : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
      (hf.smooth.fderiv_of_isOpen hf.isOpen (by simp)).mono inter_subset_left
    exact (contDiffOn_const.smulRight h₁).add (h₂.clm_comp contDiffOn_const)
  have hG : ContDiffOn ℝ ∞ (fun y => (G (f y)).inverse) O :=
    hg.metric.smooth_inverse.comp (hf.smooth.mono inter_subset_left) (fun _ hz => hz.2.1)
  have hspec (z : M) (hz : z ∈ (extChartAt A q).source) (hy : extChartAt A q z ∈ O) :
      let y := extChartAt A q z
      (P y).IsInvertible ∧ (G (f y)).IsInvertible ∧
        (G (f y) (chartD J r (j z) (h.L z))).comp (P y) = -(ContinuousLinearMap.fst ℝ ℝ E) := by
    have hv := hf.mapsTo _ hz hy.1
    have he := hf.agrees _ hz hy.1
    have hm : extChartAt J r (j z) ∈ V ∩ W := he ▸ hy.2
    have H := h.columns_spec hz hv _ (hf.deriv hz hy.1 (h.smooth.mdifferentiable (by simp) z))
      _ (hg.eval hv hm.1)
    dsimp only [P]
    rw [he, ht.eval hv hm.2]
    exact ⟨H.1, hg.metric.invertible _ hm.1, H.2⟩
  let B := {L : (ℝ × E) →L[ℝ] F | L.IsInvertible}
  have hb : IsOpen B := ContinuousLinearEquiv.isOpen
  have hi : ContDiffOn ℝ ∞ ContinuousLinearMap.inverse B :=
    hb.contDiffOn_iff.mpr fun _ hy => ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hy
  let D := O ∩ P ⁻¹' B
  let α := -(ContinuousLinearMap.fst ℝ ℝ E)
  refine ⟨fun y => (G (f y)).inverse (α.comp (P y).inverse), D,
    hP.continuousOn.isOpen_inter_preimage ho hb, ⟨hpO, (hspec p hp hpO).1⟩,
    (hG.mono inter_subset_left).clm_apply (contDiffOn_const.clm_comp
      (hi.comp (hP.mono inter_subset_left) inter_subset_right)), ?_⟩
  intro z hz hy
  obtain ⟨h₁, h₂, h₃⟩ := hspec z hz hy.1
  apply h₂.injective
  rw [h₂.self_apply_inverse]
  ext1 u
  have e := DFunLike.congr_fun h₃ ((P (extChartAt A q z)).inverse u)
  rw [ContinuousLinearMap.comp_apply, h₁.self_apply_inverse] at e
  exact e.symm

theorem smooth_generator (r : N) : ContMDiffOn A 𝓘(ℝ,F) ∞
    (fun p => chartD J r (j p) (h.L p)) (j ⁻¹' (extChartAt J r).source) := by
  intro p hp
  have hm := mem_extChartAt_source (I := A) p
  obtain ⟨Y,U,ho,hy,hs,he⟩ := h.generator_extension p p r hm hp
  have hc := (hs.contDiffAt (ho.mem_nhds hy)).contMDiffAt
  apply ContMDiffAt.contMDiffWithinAt
  apply (hc.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds' hm,
    (continuousAt_extChartAt' hm).preimage_mem_nhds (ho.mem_nhds hy)] with z hz hU
  exact (he z hz hU).symm

theorem surface : Surface A J g j h.L :=
  ⟨h.dim, h.metric, h.smooth, h.immersion, h.tangent_eq_ker,
    fun r => (h.smooth_generator r).continuousOn⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem normalized : Normalized g h.L (fun p => normal J g t (j p)) :=
  ⟨fun r => ((h.metric.toSmoothMetric.smooth_normal h.clock h.timelike).restricted_smooth h.smooth
    r).continuousOn, h.pairing⟩

end Curvature.Atoms.NullFace
