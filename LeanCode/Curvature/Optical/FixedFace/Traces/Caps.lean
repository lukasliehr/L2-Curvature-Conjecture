import Curvature.Optical.FixedFace.Traces.Inner

/-!
# The slice geometry at the caps of an incoming face

The cap claims of `st:fd109-3:face`. By continuity `TU ≤ -1/K` holds on the closed cylinder. The
spatial vectors `(Y,Z₁,Z₂)` have the Gram matrix `diag(1,γ_t)` there, so they are a basis and the
slice metric `h(t)` is positive definite at every point of the face, including both caps.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces.Face

open Sharp (X)
open RaySup (strip)
open ClosedData (times includeInterior cylinder coords scalar)
open NormalFoliation (Data spaceL)
open Atlas (coefficients differential coefficients_apply)
open Chart (Form)
open scoped Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S : ℝ}
    {a : Data (E := E) (times 0 S) M} (H : Face K S a) {z : ℝ × X}
    {χ : OpenPartialHomeomorph M E}

/-- The spatial vector `Y = n⁻¹∂_tΦ - T` on the closed cylinder. -/
def Y (z : ℝ × X) : TangentSpace 𝓘(ℝ,E) (H.x z) :=
  (H.n z)⁻¹ • mfderivWithin 𝓘(ℝ,ℝ × X) 𝓘(ℝ,E) H.x (strip S) z ((1,0) : ℝ × X)

/-- The metric of the sections on the closed cylinder. -/
def γ (z : ℝ × X) : Form X := sectionMetric a H.x z

variable (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hz : z ∈ strip S) (hx : H.x z ∈ χ.source)
include hχ hz hx

theorem Y_coords : differential hχ hx (H.Y z) = H.Yc χ z := by
  have hc := (H.chart χ hχ z hz hx).regular hz
  have hd : MDifferentiableWithinAt 𝓘(ℝ,ℝ × X) 𝓘(ℝ,E) H.x (strip S) z := by
    refine (((contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).mdifferentiableAt
      (by simp)).comp_mdifferentiableWithinAt z
        (hc.differentiableWithinAt (by simp)).mdifferentiableWithinAt).congr_of_eventuallyEq ?_
          (χ.left_inv hx).symm
    filter_upwards [H.near hz hx] with y hy using (χ.left_inv hy).symm
  have hu : UniqueMDiffWithinAt 𝓘(ℝ,ℝ × X) (strip S) z :=
    (strip_unique H.time.1 z hz).uniqueMDiffWithinAt
  have h := mfderiv_comp_mfderivWithin z
    ((contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt (by simp)) hd hu
  rw [mfderivWithin_eq_fderivWithin] at h
  have h' := DFunLike.congr_fun h ((1,0) : ℝ × X)
  rw [Y,ContinuousLinearEquiv.map_smul,Yc]
  exact congrArg ((H.n z)⁻¹ • ·) h'.symm

/-- The transport equation gives `TU ≤ -1/K`, and this persists at the caps. -/
theorem tu_le : H.tu χ (H.c χ z) ≤ -K⁻¹ := by
  have hc := ((H.pull_ext hχ hz hx (H.tu_at hχ hz hx)).regular hz).continuousWithinAt
  have : (𝓝[openStrip S] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (strip_closure H.time.1 hz)
  refine le_of_tendsto (hc.mono openStrip_sub) ?_
  filter_upwards [H.near_open hz hx] with w hw
  have hb := H.b_c hχ hw.1 hw.2
  have hp : 0 < H.optical.b (H.pt w) := H.optical.phase.positive_b (H.pt_mem hw.1)
  have hK := inv_anti₀ hp (H.nullLapse w hw.1)
  have he : H.tu χ (H.c χ w) = -(H.optical.b (H.pt w))⁻¹ := by rw [hb,inv_neg,inv_inv,neg_neg]
  rw [he]
  exact neg_le_neg hK

theorem tu_neg : H.tu χ (H.c χ z) < 0 :=
  (H.tu_le hχ hz hx).trans_lt (neg_neg_of_pos (inv_pos.mpr (zero_lt_one.trans_le H.bound)))

private theorem gram_c (v : X) :
    H.hc χ z (H.Yc χ z) (H.Yc χ z) = 1 ∧ H.hc χ z (H.Yc χ z) (H.Zc χ z v) = 0 ∧
      H.hc χ z (H.Zc χ z v) (H.Yc χ z) = 0 := by
  have hh := H.hc_ext hχ hz hx
  have hY := H.Yc_ext hχ hz hx
  have hZ : Coarea.ExtendsAt ∞ (strip S) z (fun w => H.Zc χ w v) :=
    (H.Zc_ext hχ hz hx).smooth_comp (u := fun L : X →L[ℝ] E => L v) hz
      (contDiff_id.clm_apply contDiff_const)
  have inner : ∀ w ∈ openStrip S, H.x w ∈ χ.source →
      H.hc χ w (H.Yc χ w) (H.Yc χ w) = 1 ∧ H.hc χ w (H.Yc χ w) (H.Zc χ w v) = 0 ∧
        H.hc χ w (H.Zc χ w v) (H.Yc χ w) = 0 := by
    intro w hw hx
    let p := H.pt w
    have hp := H.pt_mem hw
    have hm := H.interior.mem hw v
    have hN : a.metric p (H.optical.V p) (H.interior.Z w v) = 0 := hm.2
    have h0 : (H.optical.V p : ℝ × E).1 = 0 := H.optical.phase.horizontal_N _
    have hu := H.optical.V_unit hp
    have hs := a.metric_symm p (H.interior.Z w v) (H.optical.V p)
    have e (u u' : TangentSpace 𝓘(ℝ,E) (H.x w)) :
        H.hc χ w (differential hχ hx u) (differential hχ hx u') = a.h w.1 (H.x w) u u' := by
      change coefficients χ (a.h w.1) (χ (H.x w)) _ _ = _
      rw [coefficients_apply hχ hx,ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [hN,a.metric_apply] at hs
    rw [a.metric_apply] at hN
    rw [← H.V_coords hχ hw hx,← (H.Z_coords hχ hw hx v).2,e,e,e]
    have ht := H.pt_time hw
    refine ⟨ht ▸ hu,?_,?_⟩
    · rw [h0,mul_zero,zero_mul,zero_add] at hN
      exact ht ▸ hN
    · rw [h0,mul_zero,zero_add] at hs
      exact ht ▸ hs
  have near := (H.near_open hz hx).mono fun w hw => inner w hw.1 hw.2
  refine ⟨value_strip H.time.1 hz (f := fun w => H.hc χ w (H.Yc χ w) (H.Yc χ w)) ?_
      (near.mono fun _ h => h.1),
    value_strip H.time.1 hz (f := fun w => H.hc χ w (H.Yc χ w) (H.Zc χ w v)) ?_
      (near.mono fun _ h => h.2.1),
    value_strip H.time.1 hz (f := fun w => H.hc χ w (H.Zc χ w v) (H.Yc χ w)) ?_
      (near.mono fun _ h => h.2.2)⟩
  · exact (((hh.clm_apply hY hz).clm_apply hY hz).regular hz).continuousWithinAt
  · exact (((hh.clm_apply hY hz).clm_apply hZ hz).regular hz).continuousWithinAt
  · exact (((hh.clm_apply hZ hz).clm_apply hY hz).regular hz).continuousWithinAt

omit hχ hx in
/-- The Gram matrix of `(Y,Z₁,Z₂)` is `diag(1,γ_t)` on the closed cylinder. -/
theorem gram (v w : X) :
    a.h z.1 (H.x z) (H.Y z) (H.Y z) = 1 ∧
    a.h z.1 (H.x z) (H.Y z) (spaceZ (E := E) H.x z v) = 0 ∧
    a.h z.1 (H.x z) (spaceZ (E := E) H.x z v) (H.Y z) = 0 ∧
    a.h z.1 (H.x z) (spaceZ (E := E) H.x z v) (spaceZ (E := E) H.x z w) = H.γ z v w := by
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  have h := H.gram_c hχ hz hx v
  have e (u u' : TangentSpace 𝓘(ℝ,E) (H.x z)) : a.h z.1 (H.x z) u u' =
      H.hc (chartAt E (H.x z)) z (differential hχ hx u) (differential hχ hx u') := by
    change _ = coefficients _ (a.h z.1) (chartAt E (H.x z) (H.x z)) _ _
    rw [coefficients_apply hχ hx,ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨?_,?_,?_,rfl⟩
  · rw [e,H.Y_coords hχ hz hx]
    exact h.1
  · rw [e,H.Y_coords hχ hz hx,H.space_coords hχ hx hz]
    exact h.2.1
  · rw [e,H.Y_coords hχ hz hx,H.space_coords hχ hx hz]
    exact h.2.2

omit hχ hx in
theorem gamma_pos {v : X} (hv : v ≠ 0) : 0 < H.γ z v v :=
  (mul_pos (inv_pos.mpr (zero_lt_one.trans_le H.bound))
    (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (H.metric z hz v).1

omit hχ hx in
/-- The vectors `(Y,Z₁,Z₂)` span the tangent space of the slice, including at the caps. -/
theorem frame_span (u : TangentSpace 𝓘(ℝ,E) (H.x z)) :
    ∃ (r : ℝ) (v : X), u = r • H.Y z + spaceZ (E := E) H.x z v := by
  let L : ℝ × X →ₗ[ℝ] E :=
    (LinearMap.toSpanSingleton ℝ E (H.Y z)).coprod (spaceZ (E := E) H.x z).toLinearMap
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun p hp => ?_
    obtain ⟨h₁,h₂,h₃,h₄⟩ := H.gram hz p.2 p.2
    have hY : a.h z.1 (H.x z) (H.Y z) (L p) = 0 := by
      rw [hp]
      exact map_zero _
    have hZ : a.h z.1 (H.x z) (spaceZ (E := E) H.x z p.2) (L p) = 0 := by
      rw [hp]
      exact map_zero _
    have e (l : TangentSpace 𝓘(ℝ,E) (H.x z) →L[ℝ] ℝ) :
        l (L p) = p.1 * l (H.Y z) + l (spaceZ (E := E) H.x z p.2) :=
      (map_add l _ _).trans (congrArg (· + _) (map_smul l p.1 (H.Y z)))
    have e₁ := e (a.h z.1 (H.x z) (H.Y z))
    have e₂ := e (a.h z.1 (H.x z) (spaceZ (E := E) H.x z p.2))
    rw [hY,h₁,h₂] at e₁
    rw [hZ,h₃,h₄] at e₂
    have h0 : p.1 = 0 := by linarith
    refine Prod.ext h0 ?_
    by_contra h
    have := H.gamma_pos hz h
    linarith
  have hd : finrank ℝ (ℝ × X) = finrank ℝ E := by
    rw [finrank_prod,finrank_self,H.optical.dimension,finrank_euclideanSpace_fin]
  obtain ⟨p,hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi u
  exact ⟨p.1,p.2,hp.symm⟩

omit hχ hx in
/-- The slice metric is positive definite at every point of the face, including both caps. -/
theorem slice_positive {u : TangentSpace 𝓘(ℝ,E) (H.x z)} (hu : u ≠ 0) :
    0 < a.h z.1 (H.x z) u u := by
  obtain ⟨r,v,rfl⟩ := H.frame_span hz u
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H.gram hz v v
  have e : a.h z.1 (H.x z) (r • H.Y z + spaceZ (E := E) H.x z v)
      (r • H.Y z + spaceZ (E := E) H.x z v) = r^2 + H.γ z v v := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h₁,h₂,h₃,h₄]
    ring
  rw [e]
  by_cases hv : v = 0
  · have hr : r ≠ 0 := by
      rintro rfl
      exact hu (by rw [hv,map_zero,zero_smul,add_zero])
    rw [hv,map_zero,add_zero]
    exact sq_pos_of_ne_zero hr
  · exact add_pos_of_nonneg_of_pos (sq_nonneg r) (H.gamma_pos hz hv)

end Curvature.Optical.FixedFace.Traces.Face
