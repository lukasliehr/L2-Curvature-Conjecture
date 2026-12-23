import Curvature.Optical.AngularGeometry.SlabGradient
import Curvature.Optical.AngularGeometry.SlabSpace

/-!
# The second form of the slices in normal labels

For `st:fm093-2:prepared-buffer` and `st:fm094-1:prefix-input`. On `J × E` with the Cartesian
coordinates of `E` the second form is `k = -(2n)⁻¹∂_th`, with the derivative within the slab at the
time faces. The mixed entries of the product metric vanish, so only the time derivative remains in
the Koszul formula for `D_XT`.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Chart (Form Lin)
open ClosedData (coords productForm productForm_apply)
open Slab (side coord)

variable {J : Time.Domain} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : NormalSlab J E E) {p : ℝ × E}

/-- In the chart of the model space the components are the given ones. -/
theorem metricIn_space (x : E) : D.metricIn (chartAt E x) = D.metric := by
  funext z
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [D.metricIn_apply,D.metric_apply,spatialIn,coefficients_self]
  rfl

omit [FiniteDimensional ℝ E] in
theorem frame_space (x : E) (z : ℝ × E) :
    frame (chartAt E x) z = ContinuousLinearMap.id ℝ (ℝ × E) := by
  have h : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) z.2 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    mfderiv_id
  refine ContinuousLinearMap.ext fun X => ?_
  change (X.1,(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) z.2 : E →L[ℝ] E) X.2) = X
  rw [h]
  rfl

omit [FiniteDimensional ℝ E] in
theorem rep_space (x : E) (Y : ℝ × E → ℝ × E) : rep (chartAt E x) Y = Y := by
  funext z
  change frame (chartAt E x) (z.1,z.2) (Y (z.1,z.2)) = Y z
  rw [frame_space]
  rfl

/-- The covariant derivative in normal labels. -/
theorem cov_space (Y : ℝ × E → ℝ × E) (X : ℝ × E) : D.cov p Y X =
    fderivWithin ℝ Y (side J.carrier E) p X + (D.metric p).inverse
      (Chart.koszul (fderivWithin ℝ D.metric (side J.carrier E) p) X (Y p)) := by
  rw [cov,covIn,rep_space,ΓIn,metricIn_space]
  rfl

theorem slice_smoothWithin (hp : p.1 ∈ J.carrier) :
    ContDiffWithinAt ℝ ∞ D.slice (side J.carrier E) p := by
  have h := D.smooth_spatialIn (χ := chartAt E p.2) (z := p) ⟨hp,mem_univ _⟩
    (chart_mem_maximalAtlas p.2)
  refine h.congr (fun z _ => ?_) ?_
  · exact (coefficients_self (D.h z.1) p.2 z.2).symm
  · exact (coefficients_self (D.h p.1) p.2 p.2).symm

theorem lapse_smoothWithin (hp : p.1 ∈ J.carrier) :
    ContDiffWithinAt ℝ ∞ D.n (side J.carrier E) p :=
  D.smooth_lapseIn (χ := chartAt E p.2) (z := p) ⟨hp,mem_univ _⟩ (chart_mem_maximalAtlas p.2)

theorem time_space (z : ℝ × E) (a : ℝ) (v : E) : D.metric z (a,0) (0,v) = 0 := by
  rw [D.metric_apply]
  change -(D.n z)^2 * a * 0 + D.slice z 0 v = 0
  rw [mul_zero,map_zero,zero_apply,add_zero]

theorem space_time (z : ℝ × E) (a : ℝ) (v : E) : D.metric z (0,v) (a,0) = 0 := by
  rw [D.metric_apply]
  change -(D.n z)^2 * 0 * a + D.slice z v 0 = 0
  rw [mul_zero,zero_mul,map_zero,add_zero]

theorem space_space (z : ℝ × E) (u v : E) : D.metric z (0,u) (0,v) = D.slice z u v := by
  rw [D.metric_apply]
  change -(D.n z)^2 * 0 * 0 + D.slice z u v = _
  rw [mul_zero,zero_add]

/-- The second form is `k = -(2n)⁻¹∂_th`, one sided at the time faces. -/
theorem second_eq (hp : p.1 ∈ J.carrier) (u v : E) :
    D.k p u v = -((2 * D.n p)⁻¹ * derivWithin (fun s => D.slice (s,p.2) u v) J.carrier p.1) := by
  have hz : p ∈ side J.carrier E := ⟨hp,mem_univ _⟩
  have hun : UniqueDiffWithinAt ℝ (side J.carrier E) p := side_unique J E p hz
  have hn := (D.lapse_smoothWithin hp).differentiableWithinAt (by simp)
  have hh := (D.slice_smoothWithin hp).differentiableWithinAt (by simp)
  have h0 : D.n p ≠ 0 := (D.positive p.1 hp p.2).ne'
  have hm : HasFDerivWithinAt D.metric (fderivWithin ℝ D.metric (side J.carrier E) p)
      (side J.carrier E) p := by
    refine DifferentiableWithinAt.hasFDerivWithinAt ?_
    rw [← D.metricIn_space p.2]
    exact (((D.chart (chart_mem_maximalAtlas p.2) (isOpen_univ (X := ℝ))).smooth_g p
      (mem_patchK.mpr ⟨hp,mem_univ _⟩)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ ((isOpen_univ.prod isOpen_univ).mem_nhds ⟨mem_univ _,mem_univ _⟩))
  have hent (a b c : ℝ × E) {f : ℝ × E → ℝ} {f' : (ℝ × E) →L[ℝ] ℝ}
      (hf : HasFDerivWithinAt f f' (side J.carrier E) p) (he : ∀ z, D.metric z b c = f z) :
      fderivWithin ℝ D.metric (side J.carrier E) p a b c = f' a := by
    have h1 := (hm.clm_apply (hasFDerivWithinAt_const b _ _)).clm_apply
      (hasFDerivWithinAt_const c _ _)
    have h2 := h1.congr (fun z _ => (he z).symm) (he p).symm
    have h3 := DFunLike.congr_fun (hun.eq h2 hf) a
    simpa using h3
  obtain ⟨ψ,hψ⟩ : ∃ ψ : (ℝ × E) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun z => (D.n z)⁻¹) ψ (side J.carrier E) p :=
    ⟨_,(hn.inv h0).hasFDerivWithinAt⟩
  have hT : HasFDerivWithinAt D.T (ψ.prod 0) (side J.carrier E) p :=
    hψ.prodMk (hasFDerivWithinAt_const (0:E) _ _)
  have hA := (hh.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const u _ _)).clm_apply
    (hasFDerivWithinAt_const v _ _)
  obtain ⟨A,hA⟩ : ∃ A : (ℝ × E) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun z => D.slice z u v) A (side J.carrier E) p := ⟨_,hA⟩
  have ht : HasDerivWithinAt (fun s => D.slice (s,p.2) u v) (A (1,0)) J.carrier p.1 := by
    have hl : HasDerivWithinAt (fun s : ℝ => (s,p.2)) ((1:ℝ),(0:E)) J.carrier p.1 :=
      (hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const _ _ _)
    exact hA.comp_hasDerivWithinAt (t := side J.carrier E) p.1 hl fun s hs => ⟨hs,mem_univ _⟩
  have hJ : UniqueDiffWithinAt ℝ J.carrier p.1 :=
    uniqueDiffOn_convex (J.connected.convex (𝕜 := ℝ)) J.interior_nonempty p.1 hp
  have k0 : HasFDerivWithinAt (fun _ : ℝ × E => (0:ℝ)) (0 : (ℝ × E) →L[ℝ] ℝ)
      (side J.carrier E) p := hasFDerivWithinAt_const _ _ _
  have e1 : fderivWithin ℝ D.metric (side J.carrier E) p (0,u) (D.T p) (0,v) = 0 := by
    have hc : fderivWithin ℝ D.metric (side J.carrier E) p (0,u) ((1:ℝ),(0:E)) (0,v) = 0 :=
      hent _ _ _ k0 fun z => D.time_space z 1 v
    rw [show D.T p = (D.n p)⁻¹ • ((1:ℝ),(0:E)) from Prod.ext (by simp [T]) (by simp [T]),
      map_smul,smul_apply,hc,smul_zero]
  have e2 : fderivWithin ℝ D.metric (side J.carrier E) p (D.T p) (0,u) (0,v) =
      (D.n p)⁻¹ * A (1,0) := by
    rw [hent _ _ _ hA fun z => D.space_space z u v,
      show D.T p = (D.n p)⁻¹ • ((1:ℝ),(0:E)) from Prod.ext (by simp [T]) (by simp [T]),
      map_smul,smul_eq_mul]
  have e3 : fderivWithin ℝ D.metric (side J.carrier E) p (0,v) (0,u) (D.T p) = 0 := by
    have hc : fderivWithin ℝ D.metric (side J.carrier E) p (0,v) (0,u) ((1:ℝ),(0:E)) = 0 :=
      hent _ _ _ k0 fun z => D.space_time z 1 u
    rw [show D.T p = (D.n p)⁻¹ • ((1:ℝ),(0:E)) from Prod.ext (by simp [T]) (by simp [T]),
      map_smul,hc,smul_zero]
  have hi : (D.metric p).IsInvertible := by
    rw [← D.metricIn_space p.2]
    exact D.metricIn_invertible ⟨hp,mem_univ _⟩ (chart_mem_maximalAtlas p.2)
  have e4 : D.metric p ((ψ.prod (0 : (ℝ × E) →L[ℝ] E)) (0,u)) (0,v) = 0 := D.time_space p _ v
  rw [D.k_apply,D.cov_space,map_add,add_apply,hT.fderivWithin hun,e4,hi.self_apply_inverse,
    Chart.koszul_apply,e1,e2,e3,ht.derivWithin hJ,mul_inv]
  ring

end Curvature.Optical.AngularGeometry.NormalSlab
