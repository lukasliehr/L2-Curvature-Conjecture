import Curvature.DivCurl.Vacuum.Second

/-!
# Smoothness of the second form through an ambient cap

Use the ambient extension at the centre to evaluate every entry in one
spatial neighbourhood. The coordinate formula agrees with the geometric
second form on all of that neighbourhood, without requiring the vacuum
equation away from the original manifold.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Chart Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)
    {χ : OpenPartialHomeomorph M E}

theorem k_coefficients_smooth (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) :
    ContDiffOn ℝ ∞ (coefficients χ h.k) χ.target := by
  letI := FiniteDimensional.complete ℝ F
  apply (smooth_entries_iff (finBasis ℝ E)).mp
  intro i l
  let u := finBasis ℝ E i
  let v := finBasis ℝ E l
  apply χ.open_target.contDiffOn_iff.mpr
  intro x hx
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hx
  obtain ⟨G, V, A⟩ := h.ambient.local_extension (j p) (j p) (mem_extChartAt_source _)
  let f := position J j χ (j p)
  let n := normalCoord J T χ (j p)
  let O := patch J j χ (j p) ∩ f ⁻¹' V
  have hf : ContDiffOn ℝ ∞ f (patch J j χ (j p)) := h.position_smooth hχ _
  have hn : ContDiffOn ℝ ∞ n (patch J j χ (j p)) := h.normalCoord_smooth hχ _
  have ho := h.patch_open χ (j p)
  have hO : IsOpen O := hf.continuousOn.isOpen_inter_preimage ho A.metric.isOpen
  have hx : χ p ∈ O :=
    ⟨mem_patch hp A.source, by change position J j χ (j p) (χ p) ∈ V; rw [position_apply hp]; exact A.mem⟩
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
    (hf.fderiv_of_isOpen ho (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).mono inter_subset_left
  have hdn : ContDiffOn ℝ ∞ (fderiv ℝ n) O :=
    (hn.fderiv_of_isOpen ho (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).mono inter_subset_left
  have hΓ := A.metric.smooth_christoffel.comp (s := O) (hf.mono inter_subset_left)
    inter_subset_right
  have hd : ContDiffOn ℝ ∞ (fun y => normalD G f n y u) O :=
    (hdn.clm_apply contDiffOn_const).add
      ((hΓ.clm_apply (hdf.clm_apply contDiffOn_const)).clm_apply (hn.mono inter_subset_left))
  have hg := A.metric.smooth.comp (s := O) (hf.mono inter_subset_left) inter_subset_right
  have hb : ContDiffOn ℝ ∞ (fun y => -G (f y) (normalD G f n y u) (fderiv ℝ f y v)) O :=
    ((hg.clm_apply hd).clm_apply (hdf.clm_apply contDiffOn_const)).neg
  apply (hb.contDiffAt (hO.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hx] with y hy
  obtain ⟨q, hq, rfl⟩ := χ.surjOn hy.1.1
  have hq' : j q ∈ (extChartAt J (j p)).source := by
    have H : j (χ.symm (χ q)) ∈ (extChartAt J (j p)).source := hy.1.2
    rwa [χ.left_inv hq] at H
  have hc : extChartAt J (j p) (j q) ∈ V := by
    rw [← position_apply (J := J) hq]
    exact hy.2
  exact h.second_chart hχ hq ⟨hq', hc, A.metric, A.agrees⟩ u v

theorem k_smooth [IsManifold 𝓘(ℝ, E) ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) :
    Tensor.RegularOn b ∞ (Tensor.ofFormField h.k) univ := by
  rw [Tensor.regularOn_ofFormField_iff]
  exact fun _ hχ => (smooth_entries_iff b).mpr (h.k_coefficients_smooth hχ)

end Curvature.DivCurl.MaximalVacuum
