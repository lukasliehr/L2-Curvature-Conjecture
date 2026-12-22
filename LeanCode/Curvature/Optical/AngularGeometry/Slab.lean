import Curvature.Optical.AngularGeometry.Connection
import Curvature.Optical.ClosedData.Metric
import Curvature.Optical.Slab.Charts

/-!
# Normal products over a time domain

The slab of `st:fm114-1:geometry` without its phase. The time domain is open, half-open or
closed, and the lapse and the slice metrics have local smooth extensions at each included
endpoint, in every product chart. Vacuum and maximality are not part of the structure. In a
chart the metric is a `LocalMetric`, with all differentials taken within the slab.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Atlas (coefficients differential coefficients_apply)
open Chart (Form Lin)
open ClosedData (productForm productForm_apply productForm_smooth productForm_invertible)
open Slab (Germ SmoothParam side coord change)

/-- The metric `-n²dt² + h(t)` on `J × Σ` for a boundaryless three-manifold Σ. Values at times
outside J have no significance. -/
structure NormalSlab (J : Time.Domain) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] where
  dimension : finrank ℝ E = 3
  n : ℝ × M → ℝ
  h : ℝ → BilinearField 𝓘(ℝ,E) M
  positive : ∀ t ∈ J.carrier, ∀ x, 0 < n (t,x)
  riemannian : ∀ t ∈ J.carrier, IsRiemannian 𝓘(ℝ,E) (h t)
  smooth_n : SmoothParam E J.carrier n
  smooth_h : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ t ∈ J.carrier, ∀ x ∈ χ.source,
    Germ J.carrier (fun z : ℝ × E => coefficients χ (h z.1) z.2) (t,χ x)

namespace NormalSlab

section Time

variable (J : Time.Domain)

theorem nontrivial : J.carrier.Nontrivial := by
  obtain ⟨a,ha,b,hb,hab⟩ := J.proper
  exact ⟨a,ha,b,hb,hab.ne⟩

theorem subset_closure_interior : J.carrier ⊆ closure (interior J.carrier) := by
  have h := J.connected.convex (𝕜 := ℝ)
  rw [h.closure_interior_eq_closure_of_nonempty_interior J.interior_nonempty]
  exact subset_closure

theorem side_unique (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    UniqueDiffOn ℝ (side J.carrier E) := Slab.unique J.connected (nontrivial J)

theorem side_dense (E : Type*) [TopologicalSpace E] :
    side J.carrier E ⊆ closure (interior (side J.carrier E)) := by
  intro z hz
  rw [side,interior_prod_eq,interior_univ,closure_prod_eq,closure_univ]
  exact ⟨subset_closure_interior J hz.1,mem_univ _⟩

/-- The open time interior. -/
def times : Opens ℝ := ⟨interior J.carrier,isOpen_interior⟩

end Time

variable {J : Time.Domain} {E M Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

local notation "𝓢" => 𝓘(ℝ,E)

/-- The product of the slab with a spatial chart and an open set of angles. -/
def patch (J : Time.Domain) (χ : OpenPartialHomeomorph M E) {Ξ : Set Θ} (hΞ : IsOpen Ξ) :
    Patch (ℝ × E) Θ where
  S := side J.carrier E
  U := univ ×ˢ χ.target
  Ξ := Ξ
  unique := side_unique J E
  dense := side_dense J E
  openU := isOpen_univ.prod χ.open_target
  openΞ := hΞ

variable {χ ξ : OpenPartialHomeomorph M E} {Ξ : Set Θ} {hΞ : IsOpen Ξ}

omit [FiniteDimensional ℝ E] [ChartedSpace E M] in
theorem mem_patchK {z : ℝ × E} : z ∈ (patch J χ hΞ).K ↔ z.1 ∈ J.carrier ∧ z.2 ∈ χ.target := by
  simp [patch,Patch.K,side]

variable (D : NormalSlab J E M)

/-- The lapse in a product chart. -/
def lapseIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : ℝ := D.n (z.1,χ.symm z.2)

/-- The slice metric in a product chart. -/
def spatialIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : Form E := coefficients χ (D.h z.1) z.2

/-- The spacetime metric in a product chart. -/
def metricIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : Form (ℝ × E) :=
  productForm (D.lapseIn χ z) (D.spatialIn χ z)

/-- The future unit normal `n⁻¹∂_t` in a product chart. -/
def TIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : ℝ × E := ((D.lapseIn χ z)⁻¹,0)

theorem metricIn_apply (χ : OpenPartialHomeomorph M E) (z u v : ℝ × E) :
    D.metricIn χ z u v = -(D.lapseIn χ z)^2 * u.1 * v.1 + D.spatialIn χ z u.2 v.2 :=
  productForm_apply _ _ _ _

section Chart

variable {z : ℝ × E} (hz : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target)
include hz

theorem lapseIn_pos : 0 < D.lapseIn χ z := D.positive _ hz.1 _

theorem smooth_spatialIn (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) :
    ContDiffWithinAt ℝ ∞ (D.spatialIn χ) (side J.carrier E) z := by
  have h := D.smooth_h χ hχ z.1 hz.1 _ (χ.map_target hz.2)
  rw [χ.right_inv hz.2] at h
  exact h.regular ⟨hz.1,mem_univ _⟩

theorem smooth_lapseIn (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) :
    ContDiffWithinAt ℝ ∞ (D.lapseIn χ) (side J.carrier E) z := by
  have h := D.smooth_n χ hχ z.1 hz.1 _ (χ.map_target hz.2)
  rw [χ.right_inv hz.2] at h
  exact h.regular ⟨hz.1,mem_univ _⟩

theorem spatialIn_apply (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (u v : E) :
    D.spatialIn χ z u v = D.h z.1 (χ.symm z.2)
      ((differential hχ (χ.map_target hz.2)).symm u)
      ((differential hχ (χ.map_target hz.2)).symm v) := by
  have h := coefficients_apply hχ (χ.map_target hz.2) (D.h z.1) u v
  rwa [χ.right_inv hz.2] at h

theorem spatialIn_symm (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (u v : E) :
    D.spatialIn χ z u v = D.spatialIn χ z v u := by
  rw [D.spatialIn_apply hz hχ,D.spatialIn_apply hz hχ]
  exact (D.riemannian _ hz.1).symm _ _ _

theorem spatialIn_pos (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (v : E) (hv : v ≠ 0) :
    0 < D.spatialIn χ z v v := by
  rw [D.spatialIn_apply hz hχ]
  exact (D.riemannian _ hz.1).positive _ _
    ((map_ne_zero_iff _ (differential hχ (χ.map_target hz.2)).symm.injective).mpr hv)

theorem metricIn_symm (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (u v : ℝ × E) :
    D.metricIn χ z u v = D.metricIn χ z v u := by
  rw [metricIn_apply,metricIn_apply,mul_right_comm,D.spatialIn_symm hz hχ]

theorem metricIn_invertible (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) : (D.metricIn χ z).IsInvertible :=
  productForm_invertible (D.lapseIn_pos hz) (D.spatialIn_pos hz hχ)

theorem TIn_pair (X : ℝ × E) : D.metricIn χ z (D.TIn χ z) X = -(D.lapseIn χ z * X.1) := by
  have hn := (D.lapseIn_pos hz).ne'
  rw [metricIn_apply,TIn,map_zero,zero_apply,add_zero]
  field_simp

theorem TIn_unit : D.metricIn χ z (D.TIn χ z) (D.TIn χ z) = -1 := by
  rw [D.TIn_pair hz,TIn,mul_inv_cancel₀ (D.lapseIn_pos hz).ne']

end Chart

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The metric in a product chart, with an open set of angles as a parameter space. -/
def chart (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hΞ : IsOpen Ξ) : LocalMetric (ℝ × E) Θ where
  toPatch := patch J χ hΞ
  g := D.metricIn χ
  smooth_g := by
    intro z hz
    have h := mem_patchK.mp hz
    exact ((((D.smooth_lapseIn h hχ).pow 2).neg.smul contDiffWithinAt_const).add
      (contDiffWithinAt_const.clm_comp
        ((D.smooth_spatialIn h hχ).clm_comp contDiffWithinAt_const))).mono inter_subset_left
  symm := fun _ hz => D.metricIn_symm (mem_patchK.mp hz) hχ
  invertible := fun _ hz => D.metricIn_invertible (mem_patchK.mp hz) hχ

/-- The normal foliation of the open time interior. -/
def ambient : NormalFoliation.Data (E := E) (times J) M where
  interval := (J.connected.convex (𝕜 := ℝ)).interior.ordConnected
  dimension := by rw [D.dimension]; norm_num
  n := D.n
  h := D.h
  positive := fun t ht => D.positive t (interior_subset ht)
  riemannian := fun t ht => D.riemannian t (interior_subset ht)
  lapse := fun _ hχ _ hz => (D.smooth_lapseIn ⟨interior_subset hz.1,hz.2⟩ hχ).mono
    fun _ hw => ⟨interior_subset hw.1,mem_univ _⟩
  spatial := fun _ hχ _ hz => (D.smooth_spatialIn ⟨interior_subset hz.1,hz.2⟩ hχ).mono
    fun _ hw => ⟨interior_subset hw.1,mem_univ _⟩

end NormalSlab
end Curvature.Optical.AngularGeometry
