import Curvature.Terminal.Slots.Boundary.Basic

/-!
# Tangential derivatives of the independent normal

The chart change for the normal derivative uses metric representatives
on the actual side. It requires the map on the leaf alone. As in the
maximal case, its second form is smooth in any spatial chart.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots
open Harmonic (X)
open DivCurl
open DivCurl.MaximalVacuum (position normalCoord patch normalD position_apply
  normalCoord_apply mem_patch correction)
open Chart Atlas Hypersurface
open Tensor.WeightedContractions

local notation "I" => 𝓘(ℝ,X)
variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold J ∞ N]

namespace Plaque

variable {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    (h : Plaque g j T) {p q : M}
variable {χ : OpenPartialHomeomorph M X} {a : N} {G : F → Form F} {V : Set F}

include h in
omit [IsManifold J ∞ N] in
theorem patch_open (χ : OpenPartialHomeomorph M X) (a : N) : IsOpen (patch J j χ a) :=
  χ.isOpen_inter_preimage_symm ((isOpen_extChartAt_source a).preimage h.smooth.continuous)

include h in
theorem position_smooth (hχ : χ ∈ maximalAtlas I ∞ M) (a : N) :
    ContDiffOn ℝ ∞ (position J j χ a) (patch J j χ a) := by
  have hc : ContMDiffOn J 𝓘(ℝ, F) ∞ (extChartAt J a) (extChartAt J a).source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  exact contMDiffOn_iff_contDiffOn.mp (hc.comp (h.smooth.comp_contMDiffOn
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left)) inter_subset_right)

include h in
omit [IsManifold J ∞ N] in
theorem normalCoord_smooth (hχ : χ ∈ maximalAtlas I ∞ M) (a : N) :
    ContDiffOn ℝ ∞ (normalCoord J T χ a) (patch J j χ a) :=
  contMDiffOn_iff_contDiffOn.mp ((h.normal_smooth a).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left) inter_subset_right)

include h in
theorem position_deriv (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ha : j p ∈ (extChartAt J a).source) (v : TangentSpace I p) :
    fderiv ℝ (position J j χ a) (χ p) (differential hχ hp v) =
      chartD J a (j p) (mfderiv I J j p v) := by
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have hc : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J a) (j p) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source J])
  have hj := h.smooth.mdifferentiable (by simp)
  have he := mfderiv_comp (χ p)
    (show MDifferentiableAt I 𝓘(ℝ, F) (extChartAt J a ∘ j) (χ.symm (χ p)) by
      rw [χ.left_inv hp]
      exact hc.comp p (hj p)) hd
  rw [mfderiv_eq_fderiv, χ.left_inv hp, mfderiv_comp _ hc (hj p)] at he
  have hv := DFunLike.congr_fun he (differential hχ hp v)
  change fderiv ℝ (position J j χ a) (χ p) _ =
    chartD J a (j p) (mfderiv I J j p ((differential hχ hp).symm (differential hχ hp v))) at hv
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hv

include h in
omit [IsManifold J ∞ N] in
theorem normalCoord_deriv (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ha : j p ∈ (extChartAt J a).source) (v : TangentSpace I p) :
    fderiv ℝ (normalCoord J T χ a) (χ p) (differential hχ hp v) =
      mfderiv I 𝓘(ℝ, F) (fun q => chartD J a (j q) (T q)) p v := by
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have hc := ((h.normal_smooth a).contMDiffAt
    (((isOpen_extChartAt_source a).preimage h.smooth.continuous).mem_nhds ha)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp_of_eq hc hd (χ.left_inv hp)
  rw [mfderiv_eq_fderiv, χ.left_inv hp] at he
  have hv := DFunLike.congr_fun he (differential hχ hp v)
  change fderiv ℝ (normalCoord J T χ a) (χ p) _ =
    mfderiv I 𝓘(ℝ, F) (fun q => chartD J a (j q) (T q)) p
      ((differential hχ hp).symm (differential hχ hp v)) at hv
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hv

theorem normalD_center (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (v : TangentSpace I p) :
    normalD (h.ambient.representative (j p)) (position J j χ (j p))
      (normalCoord J T χ (j p)) (χ p) (differential hχ hp v) =
    chartD J (j p) (j p) (derivativeAlong I J h.ambient.toSmoothMetric j T p v) := by
  have ha := mem_extChartAt_source («I» := J) (j p)
  rw [normalD, h.normalCoord_deriv hχ hp ha, h.position_deriv hχ hp ha,
    position_apply hp, normalCoord_apply hp]
  unfold derivativeAlong
  rw [ContinuousLinearMap.comp_apply, (chartD_invertible J ha).self_apply_inverse]
  rfl

theorem normalD_chart (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (A : MetricRepresentative J g a (j p) G V) (v : TangentSpace I p) :
    normalD G (position J j χ a) (normalCoord J T χ a) (χ p) (differential hχ hp v) =
      chartD J a (j p) (derivativeAlong I J h.ambient.toSmoothMetric j T p v) := by
  obtain ⟨_, B⟩ := h.ambient.representative_spec (j p)
  obtain ⟨φ, W, R⟩ := h.atlas (j p) (j p) a B.source A.source
  obtain ⟨D, hx, P⟩ := R.metric_pullback B A (mdifferentiable_id («I» := J)) rfl
    (by intro z u w; rw [mfderiv_id]; rfl)
  let f := position J j χ (j p)
  let n := normalCoord J T χ (j p)
  have hc : χ p ∈ patch J j χ (j p) := mem_patch hp B.source
  have ho := (h.patch_open χ (j p)).mem_nhds hc
  have hf : ContDiffAt ℝ ∞ f (χ p) := (h.position_smooth hχ _).contDiffAt ho
  have hn : ContDiffAt ℝ ∞ n (χ p) := (h.normalCoord_smooth hχ _).contDiffAt ho
  have hw : f (χ p) ∈ W := by unfold f; rw [position_apply hp]; exact R.mem
  have hφ (z : N) (hz : z ∈ (extChartAt J (j p)).source) (hu : extChartAt J (j p) z ∈ W)
      (u : TangentSpace J z) :
      fderiv ℝ φ (extChartAt J (j p) z) (chartD J (j p) z u) = chartD J a z u := by
    have H := R.deriv hz hu (mdifferentiable_id («I» := J) z) u
    rw [mfderiv_id] at H
    exact H
  have he : (fun y => fderiv ℝ φ (f y) (n y)) =ᶠ[𝓝 (χ p)] normalCoord J T χ a := by
    filter_upwards [ho, hf.continuousAt.preimage_mem_nhds (R.isOpen.mem_nhds hw)] with y hy hy'
    exact hφ _ hy.2 hy' _
  have hx' : f (χ p) ∈ (extChartAt J (j p)).target ∩ D := by
    unfold f; rw [position_apply hp]
    exact hx
  have H := P.along_change hx' (hf.differentiableAt (by simp))
    (hn.differentiableAt (by simp)) he (differential hχ hp v)
  dsimp only [f, n] at H
  rw [← normalD, h.normalD_center hχ hp, h.position_deriv hχ hp B.source, position_apply hp,
    hφ _ B.source R.mem, hφ _ B.source R.mem, R.agrees _ B.source R.mem] at H
  rw [normalD, position_apply hp, h.position_deriv hχ hp A.source]
  exact H.symm

theorem second_chart (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (A : MetricRepresentative J g a (j p) G V) (u v : X) :
    coefficients χ h.k (χ p) u v =
      -G (position J j χ a (χ p))
        (normalD G (position J j χ a) (normalCoord J T χ a) (χ p) u)
        (fderiv ℝ (position J j χ a) (χ p) v) := by
  obtain ⟨u, rfl⟩ := (differential hχ hp).surjective u
  obtain ⟨v, rfl⟩ := (differential hχ hp).surjective v
  rw [coefficients_apply hχ hp, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, h.k_apply, h.normalD_chart hχ hp A,
    h.position_deriv hχ hp A.source, position_apply hp, A.eval A.source A.mem]

theorem k_coefficients_smooth (hχ : χ ∈ maximalAtlas 𝓘(ℝ, X) ∞ M) :
    ContDiffOn ℝ ∞ (coefficients χ h.k) χ.target := by
  letI := FiniteDimensional.complete ℝ F
  apply (smooth_entries_iff (finBasis ℝ X)).mp
  intro i l
  let u := finBasis ℝ X i
  let v := finBasis ℝ X l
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

theorem k_smooth [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ X) :
    Tensor.RegularOn b ∞ (Tensor.ofFormField h.k) univ := by
  rw [Tensor.regularOn_ofFormField_iff]
  exact fun _ hχ => (smooth_entries_iff b).mpr (h.k_coefficients_smooth hχ)

end Plaque
end Curvature.Terminal.Slots
