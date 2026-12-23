import Curvature.Angular.Arc.Circle
import Curvature.AngularCutoff.Rotation.Interpolation

/-!
# Alignment from the frame components

Lemma `st:angular:pointwise-alignment`. Let `N` be a `C¹` map from the sphere to the unit vectors of
a three-dimensional space and `Q` a linear isometry. If the differential of `N` is within `δ` of
`Q` on unit tangent vectors, then `N-Q` varies by at most `πδ` along shortest great circles. Its
value `c` at one point satisfies `1+|c| ≤ 1+πδ`, by evaluation at the direction `Q⁻¹c`.
-/

open Filter Set Module Manifold
open scoped ContDiff ENNReal Manifold Matrix Real RealInnerProductSpace
noncomputable section

namespace Curvature.AngularCutoff.Rotation

open Angular (Sphere Space planeAt identifyPlane greatCircle greatCircle_hasDerivAt roundAngle
  roundAngle_mem exists_arc_direction)
open Dispersive (angularD angularD_apply)
open Initial.Coercivity (radial radial_unit)

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : Sphere → F} {w : Sphere}

/-! ### Differentials of maps of class `C¹` -/

theorem angular_inclusion (w : Sphere) (v : planeAt w) :
    angularD (fun q : Sphere => q.val) w v = v.val := by
  obtain ⟨u,rfl⟩ := (identifyPlane w).surjective v
  exact angularD_apply _ w u

private theorem radial_fderiv (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) 1 f w) :
    HasFDerivAt (f ∘ radial) (fderiv ℝ (f ∘ radial) w.val) w.val :=
  ((radial_extension (by simp) hf).differentiableAt one_ne_zero).hasFDerivAt

theorem angular_linear (L : F →L[ℝ] G) (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) 1 f w) (v : planeAt w) :
    angularD (fun q => L (f q)) w v = L (angularD f w v) := by
  have hL : ContMDiffAt (𝓡 2) 𝓘(ℝ,G) 1 (fun q => L (f q)) w :=
    L.contDiff.contMDiff.contMDiffAt.comp w hf
  rw [differential_eq hL,differential_eq hf]
  exact DFunLike.congr_fun (L.hasFDerivAt.comp w.val (radial_fderiv hf)).fderiv v.val

/-- The differential of the difference of a map and the restriction of a linear map. -/
theorem angular_difference (L : Space →L[ℝ] F) (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) 1 f w)
    (v : planeAt w) : angularD (fun q => f q - L q.val) w v = angularD f w v - L v.val := by
  have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) 1 (fun q : Sphere => q.val) w :=
    contMDiff_coe_sphere w
  have hL : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) 1 (fun q : Sphere => L q.val) w :=
    L.contDiff.contMDiff.contMDiffAt.comp w hc
  have h := DFunLike.congr_fun ((radial_fderiv hf).sub (radial_fderiv hL)).fderiv v.val
  rw [differential_eq (hf.sub hL),← angular_inclusion w v,← angular_linear L hc,
    differential_eq hf,differential_eq hL,angular_inclusion]
  exact h

/-- The differential of a `C¹` map is bounded on the sphere. -/
theorem angular_bounded (hf : ContMDiff (𝓡 2) 𝓘(ℝ,F) 1 f) :
    ∃ C : ℝ, ∀ (w : Sphere) (v : planeAt w), ‖angularD f w v‖ ≤ C * ‖v‖ := by
  have hc : Continuous fun w : Sphere => fderiv ℝ (f ∘ radial) w.val :=
    continuous_iff_continuousAt.mpr fun w =>
      ((radial_extension (by simp) (hf w)).fderiv_right (m := 0) (by simp)).continuousAt.comp
        continuous_subtype_val.continuousAt
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,fun w v => ?_⟩
  rw [differential_eq (hf w)]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hC w (mem_univ _)) (norm_nonneg _))

/-- The mean value inequality along a shortest great circle, whose length is at most `π`. -/
theorem sphere_difference {δ : ℝ} (hδ : 0 ≤ δ) (hf : ContMDiff (𝓡 2) 𝓘(ℝ,F) 1 f)
    (hd : ∀ (w : Sphere) (v : planeAt w), ‖angularD f w v‖ ≤ δ * ‖v‖) (x y : Sphere) :
    ‖f y - f x‖ ≤ π * δ := by
  haveI : Fact (finrank ℝ Space = 3) := ⟨by simp⟩
  obtain ⟨e,he,ho,hy⟩ := exists_arc_direction x y
  have hr := roundAngle_mem x y
  have h (r : ℝ) : HasDerivAt (fun r => f (greatCircle x e he ho r))
      (fderiv ℝ (f ∘ radial) (greatCircle x e he ho r).val (velocity x e r)) r := by
    have h' := (radial_fderiv (hf (greatCircle x e he ho r))).comp_hasDerivAt r
      (greatCircle_hasDerivAt x e he ho r)
    refine h'.congr_of_eventuallyEq (.of_forall fun t => ?_)
    change _ = f (radial (greatCircle x e he ho t).val)
    rw [radial_unit]
  have hb (r : ℝ) :
      ‖fderiv ℝ (f ∘ radial) (greatCircle x e he ho r).val (velocity x e r)‖ ≤ δ := by
    have h' := hd (greatCircle x e he ho r) ⟨_,velocity_mem he ho r⟩
    rw [differential_eq (hf _)] at h'
    refine h'.trans_eq ?_
    change δ * ‖velocity x e r‖ = δ
    rw [velocity_norm he ho,mul_one]
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r _ => (h r).hasDerivWithinAt) (fun r _ => hb r) (roundAngle x y)
      (right_mem_Icc.mpr hr.1)
  have h₀ : greatCircle x e he ho 0 = x := Subtype.ext (by simp [greatCircle])
  have h₁ : greatCircle x e he ho (roundAngle x y) = y := Subtype.ext hy
  rw [h₀,h₁,sub_zero] at hm
  exact hm.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hr.2 hδ))

/-! ### Alignment with a linear isometry -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {N : Sphere → V} {δ : ℝ}

/-- A `C¹` map to unit vectors whose differential is within `δ` of a linear isometry `Q` on unit
tangent vectors is within `πδ` of `Q`. -/
theorem isometry_alignment (Q : Space ≃ₗᵢ[ℝ] V) (hN : ContMDiff (𝓡 2) 𝓘(ℝ,V) 1 N)
    (hn : ∀ w, ‖N w‖ = 1)
    (hδ : ∀ (w : Sphere) (v : planeAt w), ‖v‖ = 1 → ‖angularD N w v - Q v.val‖ ≤ δ)
    (w : Sphere) : ‖N w - Q w.val‖ ≤ π * δ ∧
      ‖angularD N w - (Q.toContinuousLinearEquiv : Space →L[ℝ] V).comp (planeAt w).subtypeL‖ ≤
        δ := by
  haveI : Fact (finrank ℝ Space = 3) := ⟨by simp⟩
  let L : Space →L[ℝ] V := Q.toContinuousLinearEquiv
  have hδ₀ : 0 ≤ δ := by
    obtain ⟨e,he,ho,-⟩ := exists_arc_direction w w
    have hm : e ∈ planeAt w := by
      rw [Angular.planeAt_eq]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).mpr ho
    exact (norm_nonneg _).trans (hδ w ⟨e,hm⟩ he)
  have hd (w : Sphere) (v : planeAt w) : ‖angularD N w v - Q v.val‖ ≤ δ * ‖v‖ := by
    obtain rfl | hv := eq_or_ne v 0
    · simp
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h := hδ w (‖v‖⁻¹ • v) (norm_smul_inv_norm (𝕜 := ℝ) hv)
    rw [map_smul,Submodule.coe_smul,map_smul,← smul_sub,norm_smul,norm_inv,norm_norm,
      inv_mul_le_iff₀ hp] at h
    linarith
  let g (q : Sphere) : V := N q - L q.val
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ,V) 1 g :=
    hN.sub (L.contDiff.contMDiff.comp contMDiff_coe_sphere)
  have hs := sphere_difference hδ₀ hg fun w v => by
    rw [show angularD g w v = _ from angular_difference L (hN w) v]
    exact hd w v
  refine ⟨?_,ContinuousLinearMap.opNorm_le_bound _ hδ₀ fun v => hd w v⟩
  by_cases hc : g w = 0
  · change ‖g w‖ ≤ _
    rw [hc,norm_zero]
    positivity
  have hp : 0 < ‖g w‖ := norm_pos_iff.mpr hc
  let q : Sphere := ⟨Q.symm (‖g w‖⁻¹ • g w),mem_sphere_zero_iff_norm.mpr (by
    rw [Q.symm.norm_map]
    exact norm_smul_inv_norm (𝕜 := ℝ) hc)⟩
  have hq : L q.val = ‖g w‖⁻¹ • g w := Q.apply_symm_apply _
  have he : ‖L q.val + g w‖ = 1 + ‖g w‖ := by
    rw [hq,show ‖g w‖⁻¹ • g w + g w = (‖g w‖⁻¹ + 1) • g w by rw [add_smul,one_smul],norm_smul,
      Real.norm_of_nonneg (by positivity),add_mul,inv_mul_cancel₀ hp.ne',one_mul]
  have hu : L q.val + g w = N q - (g q - g w) := by
    change _ = N q - (N q - L q.val - g w)
    abel
  have h := norm_sub_le (N q) (g q - g w)
  rw [← hu,he,hn] at h
  change ‖g w‖ ≤ _
  linarith [hs w q]

/-! ### The components in an orthonormal frame -/

variable (E : OrthonormalBasis (Fin 3) ℝ V) {O : Matrix (Fin 3) (Fin 3) ℝ}

/-- The components `Y_i = ⟨N,E_i⟩` of a map in an orthonormal frame. -/
def frameComponents (N : Sphere → V) (w : Sphere) : Space := WithLp.toLp 2 fun i => ⟪N w,E i⟫

/-- The supremum over the unit tangent vectors of the distance of `dY` from `O`. -/
def frameDefect (O : Matrix (Fin 3) (Fin 3) ℝ) (N : Sphere → V) : ℝ≥0∞ :=
  ⨆ (w : Sphere) (v : planeAt w) (_ : ‖v‖ = 1),
    ‖angularD (frameComponents E N) w v - WithLp.toLp 2 (O *ᵥ v.val.ofLp)‖ₑ

/-- The linear isometry `Qv = ∑ (Ov)_i E_i` of an orthogonal matrix. -/
theorem frame_isometry (hO : O ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∃ Q : Space ≃ₗᵢ[ℝ] V, (∀ v, Q v = ∑ i, (O *ᵥ v.ofLp) i • E i) ∧
      ∀ v, E.repr (Q v) = WithLp.toLp 2 (O *ᵥ v.ofLp) := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hO
  let T : Space →ₗ[ℝ] Space := Matrix.toEuclideanLin O
  have hT (v : Space) : T v = WithLp.toLp 2 (O *ᵥ v.ofLp) := rfl
  have hn (v : Space) : ‖T v‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,hT]
    have e (u : Fin 3 → ℝ) : ∑ i, u i ^ 2 = u ⬝ᵥ u := by simp [dotProduct,sq]
    rw [e,e,Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,h,Matrix.vecMul_one]
  let R : Space ≃ₗᵢ[ℝ] Space := LinearIsometry.toLinearIsometryEquiv ⟨T,hn⟩ rfl
  have hR (v : Space) : E.repr ((R.trans E.repr.symm) v) = WithLp.toLp 2 (O *ᵥ v.ofLp) :=
    E.repr.apply_symm_apply _
  refine ⟨R.trans E.repr.symm,fun v => ?_,hR⟩
  rw [← E.sum_repr ((R.trans E.repr.symm) v),hR]

/-- The alignment in coordinates. It applies to the components of a map in any orthonormal frame,
also when the inner product is only given as a bilinear form at one point. -/
theorem component_alignment {Y : Sphere → Space} (hO : O ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hY : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 Y) (hn : ∀ w, ‖Y w‖ = 1)
    (hδ : ∀ (w : Sphere) (v : planeAt w), ‖v‖ = 1 →
      ‖angularD Y w v - WithLp.toLp 2 (O *ᵥ v.val.ofLp)‖ ≤ δ) (w : Sphere) :
    ‖Y w - WithLp.toLp 2 (O *ᵥ w.val.ofLp)‖ ≤ π * δ ∧
      ∀ v : planeAt w, ‖angularD Y w v - WithLp.toLp 2 (O *ᵥ v.val.ofLp)‖ ≤ δ * ‖v‖ := by
  obtain ⟨Q,-,hQ⟩ := frame_isometry (EuclideanSpace.basisFun (Fin 3) ℝ) hO
  have h (v : Space) : Q v = WithLp.toLp 2 (O *ᵥ v.ofLp) := hQ v
  obtain ⟨h₁,h₂⟩ := isometry_alignment Q hY hn
    (fun w v hv => by rw [h]; exact hδ w v hv) w
  rw [h] at h₁
  refine ⟨h₁,fun v => ?_⟩
  rw [← h]
  exact (ContinuousLinearMap.le_opNorm (angularD Y w -
    (Q.toContinuousLinearEquiv : Space →L[ℝ] Space).comp (planeAt w).subtypeL) v).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

/-- Alignment from the frame components. The supremum of the distances of `N` from `Q` and of its
differential from `Q` is at most `1+π` times the finite defect of the components. -/
theorem pointwise_alignment (hO : O ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hN : ContMDiff (𝓡 2) 𝓘(ℝ,V) 1 N) (hn : ∀ w, ‖N w‖ = 1) :
    ∃ Q : Space ≃ₗᵢ[ℝ] V, (∀ v, Q v = ∑ i, (O *ᵥ v.ofLp) i • E i) ∧ frameDefect E O N < ⊤ ∧
      ⨆ w, (‖N w - Q w.val‖ₑ + ‖angularD N w -
        (Q.toContinuousLinearEquiv : Space →L[ℝ] V).comp (planeAt w).subtypeL‖ₑ) ≤
          ENNReal.ofReal (1 + π) * frameDefect E O N := by
  obtain ⟨Q,hQ,hr⟩ := frame_isometry E hO
  have hY : frameComponents E N = fun w => (E.repr.toContinuousLinearEquiv : V →L[ℝ] Space) (N w) :=
    funext fun w => PiLp.ext fun i => by
      change ⟪N w,E i⟫ = E.repr (N w) i
      rw [E.repr_apply_apply,real_inner_comm]
  have he (w : Sphere) (v : planeAt w) :
      ‖angularD (frameComponents E N) w v - WithLp.toLp 2 (O *ᵥ v.val.ofLp)‖ =
        ‖angularD N w v - Q v.val‖ := by
    rw [hY,angular_linear _ (hN w),← hr]
    change ‖E.repr _ - E.repr _‖ = _
    rw [← map_sub,E.repr.norm_map]
  have hf : frameDefect E O N < ⊤ := by
    obtain ⟨C,hC⟩ := angular_bounded hN
    refine lt_of_le_of_lt (iSup_le fun w => iSup₂_le fun v hv => ?_)
      (ENNReal.ofReal_lt_top (r := C + 1))
    rw [← ofReal_norm,he]
    refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
    · exact (hC w v).trans_eq (by rw [hv,mul_one])
    · rw [Q.norm_map]
      exact hv.le
  have hδ (w : Sphere) (v : planeAt w) (hv : ‖v‖ = 1) :
      ‖angularD N w v - Q v.val‖ ≤ (frameDefect E O N).toReal := by
    rw [← he,← ENNReal.ofReal_le_iff_le_toReal hf.ne,ofReal_norm]
    exact le_iSup_of_le w (le_iSup₂_of_le (f := fun (v : planeAt w) (_ : ‖v‖ = 1) =>
      ‖angularD (frameComponents E N) w v - WithLp.toLp 2 (O *ᵥ v.val.ofLp)‖ₑ) v hv le_rfl)
  refine ⟨Q,hQ,hf,iSup_le fun w => ?_⟩
  obtain ⟨h₁,h₂⟩ := isometry_alignment Q hN hn hδ w
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  conv_rhs => rw [← ENNReal.ofReal_toReal hf.ne]
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Curvature.AngularCutoff.Rotation
