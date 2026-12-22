import Curvature.Bel.BoundaryAlgebra.Null
import Curvature.Optical.ShortNull.Slab.Basic

/-!
# Sections and densities of a short null slab

Definition `st:short-null:setting` (1) and (2). Every restriction `Ψ(τ,·)`, including those at
the caps, is a surface chart of the section `P_τ = H ∩ Σ_τ`. The pulled back metrics and the
area density are smooth on the closed strip. The volume density of `T,∂_τΨ,Z₁,Z₂` is
`n √det γ_τ` at every point of the closed strip and for every orientation.
-/

open Filter Set Manifold Module
open scoped ContDiff Manifold Topology Matrix
noncomputable section

namespace Curvature.Optical.ShortNull.Slab
open Heat.Plane (X)
open Sobolev (axis)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C) {z : ℝ × X} {τ : ℝ}

local notation "𝓒" => 𝓘(ℝ,ℝ × X)
local notation "𝓟" => 𝓘(ℝ,X)
local notation "D" => Strip t₀ t₁

/-- The section `P_τ = H ∩ Σ_τ`. -/
def cross (τ : ℝ) : Set M := S.carrier ∩ t ⁻¹' {τ}

/-- `P_τ` is the image of `{τ} × ℝ²`. -/
theorem range_section (hτ : τ ∈ Icc t₀ t₁) : range (fun y : X => S.Ψ (τ,y)) = S.cross τ := by
  ext p
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨S.mem ⟨hτ,trivial⟩,S.over_time _ ⟨hτ,trivial⟩⟩
  · rintro ⟨hp,ht⟩
    obtain ⟨⟨s,y⟩,hz,rfl⟩ := S.exists_chart hp
    have h : s = τ := (S.over_time _ hz).symm.trans ht
    exact ⟨y,by rw [h]⟩

/-- The sections over `[t₀,t₁]` exhaust the hypersurface. -/
theorem carrier_eq : S.carrier = ⋃ τ ∈ Icc t₀ t₁, S.cross τ := by
  ext p
  simp only [mem_iUnion,exists_prop]
  exact ⟨fun h => ⟨t p,S.time_mem h,h,rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

theorem section_smooth (hτ : τ ∈ Icc t₀ t₁) : ContMDiff 𝓟 I ∞ (fun y : X => S.Ψ (τ,y)) :=
  S.smooth.comp_contMDiff (f := fun y : X => (τ,y))
    (contDiff_const.prodMk contDiff_id).contMDiff fun _ => ⟨hτ,trivial⟩

/-- The differential of a section is the spatial part of the differential of the chart. -/
theorem section_deriv (hτ : τ ∈ Icc t₀ t₁) (y v : X) :
    mfderiv 𝓟 I (fun y : X => S.Ψ (τ,y)) y v = S.lift (τ,y) v := by
  let f := fun y : X => (τ,y)
  have hd : HasFDerivAt f (ContinuousLinearMap.inr ℝ ℝ X) y :=
    (hasFDerivAt_const (𝕜 := ℝ) τ y).prodMk (hasFDerivAt_id _)
  have hm : MapsTo f univ D := fun _ _ => ⟨hτ,trivial⟩
  have hc := mfderivWithin_comp y ((S.smooth (f y) (hm (mem_univ y))).mdifferentiableWithinAt
    (by simp)) hd.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm
      (uniqueDiffWithinAt_univ.uniqueMDiffWithinAt)
  rw [mfderivWithin_univ,mfderivWithin_univ,mfderiv_eq_fderiv,hd.fderiv] at hc
  exact DFunLike.congr_fun hc v

theorem section_embedding (hτ : τ ∈ Icc t₀ t₁) :
    Topology.IsEmbedding (fun y : X => S.Ψ (τ,y)) :=
  S.embedding.comp (Topology.IsEmbedding.codRestrict
    (isEmbedding_prodMkRight τ) D fun _ => ⟨hτ,trivial⟩)

/-- Each `Ψ(τ,·)` is a surface chart of the section with the same constant. -/
def chart (hτ : τ ∈ Icc t₀ t₁) : SurfaceChart I g (S.cross τ) C where
  map y := S.Ψ (τ,y)
  metric := S.ambient.metric.toSmoothMetric
  one_le := S.one_le
  smooth := S.section_smooth hτ
  embedding := S.section_embedding hτ
  range_eq := S.range_section hτ
  bounds y v := by
    rw [S.section_deriv hτ]
    exact S.bounds (τ,y) ⟨hτ,trivial⟩ v

/-- The metric `γ_τ = Ψ(τ,·)*g(τ)`. -/
def γ (z : ℝ × X) : Chart.Form X := pullForm (S.lift z) (g (S.Ψ z))

theorem γ_apply (z : ℝ × X) (u v : X) :
    S.γ z u v = g (S.Ψ z) (S.lift z u) (S.lift z v) := rfl

theorem chart_metric (hτ : τ ∈ Icc t₀ t₁) (y : X) : (S.chart hτ).plane.g y = S.γ (τ,y) := by
  ext u v
  rw [SurfaceChart.plane_apply]
  change g (S.Ψ (τ,y)) (mfderiv 𝓟 I (fun y : X => S.Ψ (τ,y)) y u)
    (mfderiv 𝓟 I (fun y : X => S.Ψ (τ,y)) y v) = _
  rw [S.section_deriv hτ,S.section_deriv hτ]
  rfl

/-- The bound of the transported chart. -/
theorem γ_bounds (hz : z ∈ D) (v : X) : C⁻¹ * ‖v‖^2 ≤ S.γ z v v ∧ S.γ z v v ≤ C * ‖v‖^2 :=
  S.bounds z hz v

/-- The area density `ρ_τ = √det γ_τ`. -/
def ρ (z : ℝ × X) : ℝ := √(Matrix.of fun i j : Fin 2 => S.γ z (axis i) (axis j)).det

theorem chart_density (hτ : τ ∈ Icc t₀ t₁) (y : X) : (S.chart hτ).plane.ρ y = S.ρ (τ,y) := by
  rw [Heat.Plane.Comparable.ρ,Heat.Plane.Comparable.matrix,S.chart_metric hτ]
  rfl

theorem ρ_bounds (hz : z ∈ D) : S.ρ z ∈ Icc C⁻¹ C := by
  obtain ⟨τ,y⟩ := z
  rw [← S.chart_density hz.1]
  exact (S.chart hz.1).plane.density y

theorem ρ_pos (hz : z ∈ D) : 0 < S.ρ z :=
  (inv_pos.mpr (zero_lt_one.trans_le S.one_le)).trans_le (S.ρ_bounds hz).1

/-- The metrics of the sections are smooth on the closed strip. -/
theorem γ_smooth : ContDiffOn ℝ ∞ S.γ D := by
  have h := pull_smooth S.ambient.metric.toSmoothMetric S.unique S.smooth
  refine contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun v => ?_
  exact (h.clm_apply (contDiffOn_const (c := ((0,u) : ℝ × X)))).clm_apply
    (contDiffOn_const (c := ((0,v) : ℝ × X)))

theorem det_pos (hz : z ∈ D) :
    0 < (Matrix.of fun i j : Fin 2 => S.γ z (axis i) (axis j)).det :=
  Real.sqrt_pos.mp (S.ρ_pos hz)

/-- The area density is smooth on the closed strip. -/
theorem ρ_smooth : ContDiffOn ℝ ∞ S.ρ D := by
  refine ContDiffOn.sqrt ?_ fun z hz => (S.det_pos hz).ne'
  have h (i j : Fin 2) : ContDiffOn ℝ ∞ (fun z => S.γ z (axis i) (axis j)) D :=
    (S.γ_smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  simp only [Matrix.det_fin_two,Matrix.of_apply]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

/-- The lapse along the chart is smooth on the closed strip. -/
theorem lapse_smooth : ContDiffOn ℝ ∞ (fun z => lapse I g t (S.Ψ z)) D :=
  contMDiffOn_iff_contDiffOn.mp
    ((Coarea.scalar_contMDiff S.ambient.smooth_lapse).comp_contMDiffOn S.smooth)

theorem lapse_mem (hz : z ∈ D) : lapse I g t (S.Ψ z) ∈ Ioc 0 1 :=
  ⟨S.lapse_pos _,S.lapse_le _ (by rw [S.over_time z hz]; exact hz.1)⟩

/-- The density of `T,∂_τΨ,Z₁,Z₂` is `n √det γ_τ`, also at the caps. -/
theorem frame_weight (hz : z ∈ D) :
    Bel.BoundaryAlgebra.weight (S.ambient.metric.toSmoothMetric.flat (S.Ψ z))
      (normal I g t (S.Ψ z)) ![S.push z (1,0),S.lift z (axis 0),S.lift z (axis 1)] =
        lapse I g t (S.Ψ z) * S.ρ z := by
  letI := tangent_finite I (S.Ψ z)
  have he : (Matrix.of fun i j : Fin 2 => S.ambient.metric.toSmoothMetric.flat (S.Ψ z)
      (![S.lift z (axis 0),S.lift z (axis 1)] i) (![S.lift z (axis 0),S.lift z (axis 1)] j)) =
      Matrix.of fun i j : Fin 2 => S.γ z (axis i) (axis j) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hp (v : X) : g (S.Ψ z) (S.L (S.Ψ z)) (S.lift z v) = 0 := S.orthogonal z hz (0,v)
  rw [Bel.BoundaryAlgebra.weight_null (S.ambient.metric.toSmoothMetric.flat (S.Ψ z))
    S.ambient.dim (normal I g t (S.Ψ z)) (S.L (S.Ψ z)) (S.push z (1,0)) (S.lift z (axis 0))
    (S.lift z (axis 1)) (lapse I g t (S.Ψ z)) (S.ambient.unit _) (S.null (S.mem hz))
    ((S.ambient.metric.symm _ _ _).trans (S.normalized (S.mem hz)))
    (S.lift_perp_T hz _) (S.lift_perp_T hz _) (hp _) (hp _) (S.ambient.metric.symm _)
    (S.lapse_pos _) (by rw [S.push_axis hz,sub_self]; exact Submodule.zero_mem _)
    (by rw [he]; exact (S.det_pos hz).le),he]
  rfl

/-- The same density from the volume form of each orientation of the tangent space. -/
theorem frame_volume (hz : z ∈ D)
    (o : Orientation ℝ (TangentSpace I (S.Ψ z)) Slot) :
    letI := tangent_finite I (S.Ψ z)
    |Bel.volume (S.ambient.metric.toSmoothMetric.flat (S.Ψ z)) o
      (Fin.cons (normal I g t (S.Ψ z))
        ![S.push z (1,0),S.lift z (axis 0),S.lift z (axis 1)])| =
        lapse I g t (S.Ψ z) * S.ρ z := by
  letI := tangent_finite I (S.Ψ z)
  rw [← Bel.BoundaryAlgebra.weight_eq _ o S.ambient.dim]
  exact S.frame_weight hz

end Curvature.Optical.ShortNull.Slab
