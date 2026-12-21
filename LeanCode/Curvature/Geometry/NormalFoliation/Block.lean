import Curvature.Geometry.NormalFoliation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The time and space blocks of a normal metric

For `st:geometry:normal-foliation`, recover the full inverse on
spatial and temporal covectors, verify smoothness of the normal and
the geometric second form, and construct the metric on each slice.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} {n : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E}

theorem split (v : ℝ × E) : v = v.1 • time E + space v.2 := by
  ext <;> simp [time,space]

theorem covector_ext {a b : Lin (ℝ × E) ℝ}
    (ht : a (time E) = b (time E)) (hs : ∀ v, a (space v) = b (space v)) : a = b := by
  apply ContinuousLinearMap.ext
  intro v
  rw [split v,map_add,map_add,map_smul,map_smul,ht,hs]

theorem slice_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (slice f z.1) z.2 = (fderiv ℝ f z).comp (spaceL E) := by
  have hd : HasFDerivAt (fun x : E => (z.1,x)) (spaceL E) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact (hf.hasFDerivAt.comp z.2 hd).fderiv

namespace Block
variable (B : Block U n h g)
include B

theorem isOpen : IsOpen U := B.ambient.isOpen

theorem time_time (hz : z ∈ U) : g z (time E) (time E) = -(n z)^2 := by
  simp [B.block z hz,time]

theorem time_space (hz : z ∈ U) (v : E) : g z (time E) (space v) = 0 := by
  simp [B.block z hz,time,space]

theorem space_time (hz : z ∈ U) (v : E) : g z (space v) (time E) = 0 := by
  rw [B.ambient.symm z hz,B.time_space hz]

theorem space_space (hz : z ∈ U) (v w : E) : g z (space v) (space w) = h z v w := by
  simp [B.block z hz,space]

theorem spatial_symm (hz : z ∈ U) (v w : E) : h z v w = h z w v := by
  rw [← B.space_space hz, B.ambient.symm z hz, B.space_space hz]

theorem normal_unit (hz : z ∈ U) : g z (normal n z) (normal n z) = -1 := by
  rw [normal,map_smul (g z),smul_apply,map_smul,B.time_time hz,smul_eq_mul,smul_eq_mul]
  have := B.positive z hz
  field_simp

theorem orthogonal (hz : z ∈ U) (v : E) : g z (normal n z) (space v) = 0 := by
  rw [normal,map_smul,smul_apply,B.time_space hz,smul_zero]

theorem normal_time (hz : z ∈ U) : g z (normal n z) (time E) = -n z := by
  rw [normal,map_smul,smul_apply,B.time_time hz,smul_eq_mul]
  have := B.positive z hz
  field_simp

theorem reciprocal_smooth : ContDiffOn ℝ ∞ (fun z => (n z)⁻¹) U :=
  B.lapse.inv (fun z hz => (B.positive z hz).ne')

theorem normal_smooth : ContDiffOn ℝ ∞ (normal n) U :=
  B.reciprocal_smooth.smul contDiffOn_const

theorem grad_log (hz : z ∈ U) :
    grad h (Real.log ∘ n) z = (n z)⁻¹ • grad h n z := by
  have hd := (B.lapse.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have he := (Real.hasDerivAt_log (B.positive z hz).ne').comp_hasFDerivAt z hd.hasFDerivAt
  have hs : spatialD (Real.log ∘ n) z = (n z)⁻¹ • spatialD n z := by
    rw [spatialD,he.fderiv]
    rfl
  rw [grad,hs,map_smul]
  rfl

theorem pair_ext (hz : z ∈ U) {v w : ℝ × E}
    (ht : g z v (time E) = g z w (time E))
    (hs : ∀ a, g z v (space a) = g z w (space a)) : v = w :=
  (B.ambient.invertible z hz).injective (covector_ext ht hs)

variable [FiniteDimensional ℝ E]

theorem spatial_invertible (hz : z ∈ U) : (h z).IsInvertible := by
  apply Form.invertible_of_injective
  intro u v he
  by_contra hne
  have hpos := B.spacelike z hz (u-v) (sub_ne_zero.mpr hne)
  rw [map_sub (h z),he,sub_self,zero_apply] at hpos
  exact lt_irrefl _ hpos

theorem slice_metric (t : ℝ) : IsMetricOn (slice h t) (sliceDomain U t) :=
  ⟨B.isOpen.preimage (continuous_const.prodMk continuous_id),
    B.spatial.comp (f := fun x => (t,x)) (contDiffOn_const.prodMk contDiffOn_id)
      (mapsTo_preimage _ _), fun _ hx => B.spatial_symm hx, fun _ hx => B.spatial_invertible hx⟩

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun z => (h z).inverse) U := by
  letI := FiniteDimensional.complete ℝ E
  apply B.isOpen.contDiffOn_iff.mpr
  intro z hz
  exact (B.spatial_invertible hz).contDiffAt_map_inverse.comp z
    (B.spatial.contDiffAt (B.isOpen.mem_nhds hz))

theorem inverse_space (hz : z ∈ U) (α : Lin E ℝ) :
    (g z).inverse (α.comp (ContinuousLinearMap.snd ℝ ℝ E)) = space ((h z).inverse α) := by
  apply B.pair_ext hz
  · rw [(B.ambient.invertible _ hz).self_apply_inverse, B.space_time hz]
    exact map_zero α
  · intro v
    rw [(B.ambient.invertible _ hz).self_apply_inverse, B.space_space hz,
      (B.spatial_invertible hz).self_apply_inverse]
    rfl

omit [FiniteDimensional ℝ E] in
theorem inverse_time (hz : z ∈ U) :
    (g z).inverse (ContinuousLinearMap.fst ℝ ℝ E) = (-(n z)^2)⁻¹ • time E := by
  apply B.pair_ext hz
  · rw [(B.ambient.invertible _ hz).self_apply_inverse, map_smul, smul_apply, B.time_time hz,
      smul_eq_mul, inv_mul_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ (B.positive _ hz).ne'))]
    rfl
  · intro v
    rw [(B.ambient.invertible _ hz).self_apply_inverse,map_smul,smul_apply,B.time_space hz,smul_zero]
    rfl

theorem shape_lower (hz : z ∈ U) (K : ℝ × E → Form E) (u v : E) :
    h z (shape h K z u) v = K z u v := by
  rw [shape,ContinuousLinearMap.comp_apply,(B.spatial_invertible hz).self_apply_inverse]

theorem grad_lower (hz : z ∈ U) (f : ℝ × E → ℝ) (v : E) :
    h z (grad h f z) v = fderiv ℝ f z (space v) := by
  rw [grad,(B.spatial_invertible hz).self_apply_inverse]
  rfl

theorem normalD_smooth : ContDiffOn ℝ ∞ (normalD n g) U := by
  letI := FiniteDimensional.complete ℝ E
  let L : Lin (Lin (ℝ × E) (Lin (ℝ × E) (ℝ × E))) (Lin (ℝ × E) (Lin (ℝ × E) (ℝ × E))) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (ℝ × E) (ℝ × E) (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
  have hL := L.contDiff.comp_contDiffOn B.ambient.smooth_christoffel
  exact ((B.normal_smooth.fderiv_of_isOpen B.isOpen (by simp)).add
    (hL.clm_apply B.normal_smooth)).clm_comp contDiffOn_const

theorem k_smooth : ContDiffOn ℝ ∞ (k n g) U := by
  have hp : ContDiffOn ℝ ∞ (fun _ : ℝ × E => (spaceL E).precomp ℝ
      (τ := RingHom.id ℝ)) U := contDiffOn_const
  exact (hp.clm_comp (B.ambient.smooth.clm_comp B.normalD_smooth)).neg

end Block
end Curvature.NormalFoliation
