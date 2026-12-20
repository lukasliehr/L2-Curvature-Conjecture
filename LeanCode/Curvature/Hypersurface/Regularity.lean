import Curvature.Hypersurface.Splitting

/-!
# Smooth fields along the slice

A linear left inverse to the inclusion extends local fields in a
transverse direction. The derivative along the slice is independent of
the extension, and the coordinate formula gives smooth bilinear fields.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Hypersurface.Slice

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Slice E F) {x : E}

theorem along_extension {Y : E → F} {Z : F → F}
    (hZ : DifferentiableAt ℝ Z (s.L x)) (he : Y =ᶠ[𝓝 x] Z ∘ s.L) (u : E) :
    s.along Y x u = fderiv ℝ Z (s.L x) (s.L u) + christoffel s.g (s.L x) (s.L u) (Z (s.L x)) := by
  rw [along, he.fderiv_eq (𝕜 := ℝ), he.eq_of_nhds, fderiv_comp x hZ s.L.differentiableAt,
    s.L.fderiv, ContinuousLinearMap.comp_apply, Function.comp_apply]

theorem along_smul (Y : E → F) (f : E → ℝ) (hy : DifferentiableAt ℝ Y x)
    (hf : DifferentiableAt ℝ f x) (u : E) :
    s.along (f • Y) x u = fderiv ℝ f x u • Y x + f x • s.along Y x u := by
  rw [along, (hf.hasFDerivAt.smul hy.hasFDerivAt).fderiv, along]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, show (f • Y) x = f x • Y x from rfl, map_smul,
    smul_add]
  abel

variable [FiniteDimensional ℝ F]

theorem extend_field {Y : E → F} (hY : ContDiffOn ℝ ∞ Y s.U) :
    ∃ (W : Set F) (Z : F → F), IsOpen W ∧ MapsTo s.L s.U W ∧ W ⊆ s.V ∧
      ContDiffOn ℝ ∞ Z W ∧ Y = Z ∘ s.L := by
  obtain ⟨P, hp⟩ := s.L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr s.injective)
  let L : Lin F E := P.toContinuousLinearMap
  have he (v : E) : L (s.L v) = v := DFunLike.congr_fun hp v
  refine ⟨s.V ∩ L ⁻¹' s.U, Y ∘ L, s.ambient.isOpen.inter (s.metric.isOpen.preimage L.continuous),
    fun v hv => ⟨s.maps hv, ?_⟩, inter_subset_left, hY.comp L.contDiff.contDiffOn
      (fun _ hw => hw.2), ?_⟩
  · simpa only [mem_preimage, he] using hv
  · funext v
    rw [Function.comp_apply, Function.comp_apply, he]

theorem smooth_along {Y : E → F} (hY : ContDiffOn ℝ ∞ Y s.U) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ Y x +
      ((christoffel s.g (s.L x)).flip (Y x)).comp s.L) s.U := by
  have hΓ := s.ambient.smooth_christoffel.comp s.L.contDiff.contDiffOn s.maps
  have hf := (flipOp (E := F) (F := F)).contDiff.comp_contDiffOn hΓ
  exact (hY.fderiv_of_isOpen s.metric.isOpen (by simp)).add
    ((hf.clm_apply hY).clm_comp contDiffOn_const)

theorem smooth_normalD : ContDiffOn ℝ ∞ s.normalD s.U := s.smooth_along s.smooth

theorem smooth_b : ContDiffOn ℝ ∞ s.b s.U := by
  have hg := s.ambient.smooth.comp s.L.contDiff.contDiffOn s.maps
  have hL : ContDiffOn ℝ ∞ (fun _ : E => (s.L.precomp ℝ : Lin (Lin F ℝ) (Lin E ℝ))) s.U := contDiffOn_const
  exact (hL.clm_comp (hg.clm_comp s.smooth_normalD)).const_smul s.ε

theorem smooth_shape [FiniteDimensional ℝ E] : ContDiffOn ℝ ∞ s.shape s.U :=
  s.metric.smooth_inverse.clm_comp s.smooth_b

theorem smooth_mean [FiniteDimensional ℝ E] : ContDiffOn ℝ ∞ s.mean s.U :=
  (traceL (E := E)).contDiff.comp_contDiffOn s.smooth_shape

theorem smooth_normSq [FiniteDimensional ℝ E] : ContDiffOn ℝ ∞ s.normSq s.U :=
  (traceL (E := E)).contDiff.comp_contDiffOn (s.smooth_shape.clm_comp s.smooth_shape)

end Curvature.Hypersurface.Slice
