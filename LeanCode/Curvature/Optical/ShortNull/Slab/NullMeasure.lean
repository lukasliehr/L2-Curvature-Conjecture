import Curvature.Bel.Boundary
import Curvature.Optical.ShortNull.Slab.Interior
import Curvature.Optical.ShortNull.Slab.Norms

/-!
# The weighted measure is the normalized null measure

Definition `st:short-null:setting` (2) with `st:bel:boundary` (b), (c). For every realization of
the interior of the hypersurface as an embedded three-manifold, and for every normalized
transversal, the null measure of the normal L is carried to `ν_L`. The transported chart is one
coordinate system of the realization and T is one of the transversals.
-/

open Filter MeasureTheory Set Manifold Module
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull.Slab
open Heat.Plane (X)
open Sobolev (axis)
open Bel.Boundary (Normalized Along)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C) {z : ℝ × X}

local notation "𝓒" => 𝓘(ℝ,ℝ × X)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "𝓥" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
local notation "D" => Strip t₀ t₁

section Chart

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace E₃ Q] [IsManifold 𝓥 ∞ Q] {j : Q → M}
    (hj : ContMDiff 𝓥 I ∞ j) (hi : ∀ q, Function.Injective (mfderiv 𝓥 I j q))
    (he : Topology.IsEmbedding j) (hr : range j = S.Ψ '' Core t₀ t₁)
include hj hi he hr

/-- The transported chart gives a smooth coordinate system of every realization. -/
theorem exists_core_chart : ∃ (κ : ℝ × X → Q) (θ : Q → ℝ × X),
    (∀ z ∈ Core t₀ t₁, j (κ z) = S.Ψ z) ∧ (∀ q, θ q ∈ Core t₀ t₁) ∧
    (∀ q, S.Ψ (θ q) = j q) ∧ ContMDiffOn 𝓒 𝓥 ∞ κ (Core t₀ t₁) ∧ ContMDiff 𝓥 𝓒 ∞ θ := by
  haveI : Nonempty Q := by
    have hz : S.Ψ ((t₀+t₁)/2,0) ∈ range j := hr.ge (mem_image_of_mem _
      ⟨⟨by linarith [S.lt],by linarith [S.lt]⟩,trivial⟩)
    exact ⟨hz.choose⟩
  have hm (q : Q) : j q ∈ S.carrier := by
    obtain ⟨z,hz,h⟩ := hr.le (mem_range_self q)
    exact h ▸ S.mem (core_subset hz)
  obtain ⟨θ,hc,h₁,h₂⟩ := S.exists_strip_lift hj.continuous hm
  have h₃ (q : Q) : θ q ∈ Core t₀ t₁ := by
    obtain ⟨z,hz,h⟩ := hr.le (mem_range_self q)
    rwa [← S.injOn (core_subset hz) (h₁ q) (h.trans (h₂ q).symm)]
  let κ := fun z => Function.invFun j (S.Ψ z)
  have hκ : ∀ z ∈ Core t₀ t₁, j (κ z) = S.Ψ z := fun z hz =>
    Function.invFun_eq (hr.ge (mem_image_of_mem _ hz))
  have hs : ContMDiffOn 𝓒 I ∞ (j ∘ κ) (Core t₀ t₁) :=
    (S.smooth.mono core_subset).congr hκ
  refine ⟨κ,θ,hκ,h₃,h₂,fun z hz => ?_,fun q => ?_⟩
  · exact corestrict (hj _) (hi _) ((he.continuousOn_iff.mpr hs.continuousOn) z hz) (hs z hz)
  · have hd : Function.Injective (mfderiv 𝓒 I S.Ψ (θ q)) := by
      rw [S.core_deriv (h₃ q)]
      exact S.immersion (h₁ q)
    refine corestrict (s := univ) (S.core_smooth (h₃ q)) hd hc.continuousWithinAt ?_
    rw [show S.Ψ ∘ θ = j from funext h₂]
    exact (hj q).contMDiffWithinAt

/-- The transported chart as admissible coordinates in the null measure. -/
theorem exists_coordinates : ∃ C : MetricCoordinates 𝓥 Q, C.target = univ ∧
    C.source = prependTime 2 '' Core t₀ t₁ ∧
    ∀ z ∈ Core t₀ t₁, j (C.toFun (prependTime 2 z)) = S.Ψ z := by
  obtain ⟨κ,θ,h₁,h₂,h₃,hκ,hθ⟩ := S.exists_core_chart hj hi he hr
  let e := prependTime 2
  have ho : IsOpen (e '' Core t₀ t₁) := e.toHomeomorph.isOpenMap _ core_open
  have hm : MapsTo e.symm (e '' Core t₀ t₁) (Core t₀ t₁) := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [e.symm_apply_apply]
  have hf : ContMDiffOn 𝓥 𝓥 1 (κ ∘ e.symm) (e '' Core t₀ t₁) :=
    (hκ.of_le (by simp)).comp e.symm.contDiff.contMDiff.contMDiffOn hm
  have hg : ContMDiff 𝓥 𝓥 1 (e ∘ θ) := e.contDiff.contMDiff.comp (hθ.of_le (by simp))
  refine ⟨{
    toFun := κ ∘ e.symm
    invFun := e ∘ θ
    source := e '' Core t₀ t₁
    target := univ
    map_source' := fun _ _ => trivial
    map_target' := fun q _ => mem_image_of_mem _ (h₂ q)
    left_inv' := ?_
    right_inv' := fun q _ => ?_
    source_borel := ?_
    source_unique := ho.uniqueDiffOn
    target_open := isOpen_univ
    parametrization := hf
    coordinates := hg.contMDiffOn },rfl,rfl,fun z hz => ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have h : θ (κ z) = z := S.injOn (core_subset (h₂ _)) (core_subset hz)
      ((h₃ _).trans (h₁ z hz))
    simp only [Function.comp_apply,e.symm_apply_apply,h]
  · apply he.injective
    simp only [Function.comp_apply,e.symm_apply_apply]
    exact (h₁ _ (h₂ q)).trans (h₃ q)
  · letI := borel E₃
    letI : BorelSpace E₃ := ⟨rfl⟩
    exact ho.measurableSet
  · change j (κ (e.symm (e z))) = _
    rw [e.symm_apply_apply,h₁ z hz]

omit [IsManifold 𝓥 ∞ Q] hi he hr in
/-- The columns of the hypersurface in the transported chart are `∂_τΨ,Z₁,Z₂`. -/
theorem chart_columns {K : MetricCoordinates 𝓥 Q} (hs : K.source = prependTime 2 '' Core t₀ t₁)
    (hc : ∀ z ∈ Core t₀ t₁, j (K.toFun (prependTime 2 z)) = S.Ψ z) (hz : z ∈ Core t₀ t₁)
    (v : ℝ × X) :
    HEq (Bel.Boundary.column I j K (prependTime 2 z) (prependTime 2 v)) (S.push z v) := by
  let e := prependTime 2
  have hx : e z ∈ K.source := hs.ge (mem_image_of_mem _ hz)
  have ho : IsOpen K.source := hs ▸ e.toHomeomorph.isOpenMap _ core_open
  have hk : MDifferentiableAt 𝓥 𝓥 K.toFun (e z) :=
    (K.parametrization.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hd : K.paramD (e z) = mfderiv 𝓥 𝓥 K.toFun (e z) :=
    mfderivWithin_of_mem_nhds (ho.mem_nhds hx)
  have h₁ : mfderiv 𝓥 I (j ∘ K.toFun) (e z) =
      (mfderiv 𝓥 I j (K.toFun (e z))).comp (K.paramD (e z)) := by
    rw [hd]
    exact mfderiv_comp (e z) (hj.mdifferentiable (by simp) _) hk
  have hev : (j ∘ K.toFun) ∘ e =ᶠ[𝓝 z] S.Ψ :=
    (core_open.mem_nhds hz) |> fun h => Filter.mem_of_superset h fun y hy => hc y hy
  have he' : MDifferentiableAt 𝓒 𝓥 e z :=
    (e.contDiff.contMDiff z).mdifferentiableAt (one_ne_zero (α := WithTop ℕ∞))
  have h₂ : mfderiv 𝓒 I ((j ∘ K.toFun) ∘ e) z =
      (mfderiv 𝓥 I (j ∘ K.toFun) (e z)).comp (mfderiv 𝓒 𝓥 e z) :=
    mfderiv_comp z ((hj.mdifferentiable (by simp) _).comp (e z) hk) he'
  have h₃ : mfderiv 𝓒 𝓥 e z = (e : ℝ × X →L[ℝ] E₃) := by
    rw [mfderiv_eq_fderiv]
    exact e.fderiv
  rw [h₁,h₃] at h₂
  have h₄ : HEq (mfderiv 𝓒 I ((j ∘ K.toFun) ∘ e) z v) (mfderiv 𝓒 I S.Ψ z v) := by
    rw [hev.mfderiv_eq]
    exact HEq.rfl
  rw [S.core_deriv hz] at h₄
  exact (heq_of_eq (DFunLike.congr_fun h₂ v).symm).trans h₄

end Chart

private theorem weight_congr (hg : IsLorentzian I g) {p q : M} (h : p = q)
    {u : Fin 3 → TangentSpace I p} {v : Fin 3 → TangentSpace I q} (hu : ∀ i, HEq (u i) (v i)) :
    Bel.BoundaryAlgebra.weight (hg.toSmoothMetric.flat p) (normal I g t p) u =
      Bel.BoundaryAlgebra.weight (hg.toSmoothMetric.flat q) (normal I g t q) v := by
  subst h
  rw [show u = v from funext fun i => eq_of_heq (hu i)]

variable [MeasurableSpace M] [BorelSpace M] {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace E₃ Q] [IsManifold 𝓥 ∞ Q] [MeasurableSpace Q] [BorelSpace Q]
    [SecondCountableTopology Q] {j : Q → M} {W V : Along I j}

omit [MeasurableSpace M] [BorelSpace M] in
theorem volume_core : volume.restrict (Strip t₀ t₁) = volume.restrict (Core t₀ t₁) := by
  rw [Strip,ClosedData.cylinder,Core,Measure.volume_eq_prod,← Measure.prod_restrict,
    ← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Icc]

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Q] [BorelSpace Q]
    [SecondCountableTopology Q] [IsManifold 𝓥 ∞ Q] in
/-- The density of the null measure in the transported chart is `n √det γ_τ`. -/
theorem chart_density_eq (h : Bel.Boundary.Surface 𝓥 I g j W) (hv : Normalized g W V)
    (hW : ∀ q, W q = S.L (j q)) (hm : ∀ q, j q ∈ S.carrier) {K : MetricCoordinates 𝓥 Q}
    (hs : K.source = prependTime 2 '' Core t₀ t₁)
    (hc : ∀ z ∈ Core t₀ t₁, j (K.toFun (prependTime 2 z)) = S.Ψ z) (hz : z ∈ Core t₀ t₁) :
    h.density K V (prependTime 2 z) = lapse I g t (S.Ψ z) * S.ρ z := by
  have hx : prependTime 2 z ∈ K.source := hs.ge (mem_image_of_mem _ hz)
  have ht (q : Q) : g (j q) (W q) (normal I g t (j q)) = -1 := by
    rw [hW]
    exact S.normalized (hm q)
  rw [h.density_eq K hx (X := fun q => normal I g t (j q)) (hv.pairing _) (ht _),
    ← S.frame_weight (core_subset hz)]
  refine weight_congr S.ambient.metric (hc z hz) fun i => ?_
  have hk := S.chart_columns h.smooth hs hc hz
  fin_cases i
  · exact (heq_of_eq (congrArg (Bel.Boundary.column I j K (prependTime 2 z))
      (Fourier.HyperplaneTrace.prepend_axis 2).symm)).trans (hk (1,0))
  · exact (heq_of_eq (congrArg (Bel.Boundary.column I j K (prependTime 2 z))
      (Fourier.HyperplaneTrace.prepend_spatial (0 : Fin 2)).symm)).trans (hk (0,axis 0))
  · exact (heq_of_eq (congrArg (Bel.Boundary.column I j K (prependTime 2 z))
      (Fourier.HyperplaneTrace.prepend_spatial (1 : Fin 2)).symm)).trans (hk (0,axis 1))

/-- `ν_L` is the normalized null measure of `st:bel:boundary`, for every realization of the
interior of the hypersurface and every normalized transversal V. -/
theorem null_measure (h : Bel.Boundary.Surface 𝓥 I g j W) (hv : Normalized g W V)
    (hW : ∀ q, W q = S.L (j q)) (he : Topology.IsEmbedding j)
    (hr : range j = S.Ψ '' Core t₀ t₁) : (h.measure hv).map j = S.nullMeasure := by
  have hm (q : Q) : j q ∈ S.carrier := by
    obtain ⟨z,hz,h⟩ := hr.le (mem_range_self q)
    exact h ▸ S.mem (core_subset hz)
  obtain ⟨K,ht,hs,hc⟩ := S.exists_coordinates h.smooth h.immersion he hr
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hj : Measurable j := h.smooth.continuous.measurable
  have hp := measurePreserving_prependTime_restrict 2 (Ioo t₀ t₁)
  have hK := h.lintegral_patch hv K (hf.comp hj)
  rw [ht,Measure.restrict_univ,hs,← hp.lintegral_comp_emb
    (prependTime 2).toHomeomorph.measurableEmbedding] at hK
  rw [lintegral_map hf hj,S.lintegral_null hf,volume_core]
  refine hK.trans ?_
  rw [Core,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  refine lintegral_congr_ae ?_
  have ha : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Ioo t₀ t₁)).prod (volume : Measure X),
      z ∈ Core t₀ t₁ := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ae_restrict_mem core_open.measurableSet
  filter_upwards [ha] with z hz
  rw [S.chart_density_eq h hv hW hm hs hc hz]
  exact congrArg (fun p => f p * _) (hc z hz)

/-- The realization by the chart, so that the previous identity applies to at least one. -/
theorem realize_measure : (S.realize_surface.measure (S.time_normalized
      S.realize_smooth.continuous fun x => S.mem (core_subset x.2))).map S.realize =
    S.nullMeasure :=
  S.null_measure _ _ (fun _ => rfl) S.realize_embedding S.realize_range

end Curvature.Optical.ShortNull.Slab
