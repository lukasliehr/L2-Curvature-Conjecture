import Curvature.Measure.Polar
import Curvature.Measure.PolarJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Chart formula for the spherical cone measure

Part 1, Lemma 4.15 (`st:fm004-1:polar-measure`). Restrict the parametrization
to the preimage of a Borel patch, apply the injective Euclidean change of
variables on its cone, then integrate the radial factor. No global
measurability or global differentiability of the chart extension is used.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal Pointwise

namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → sphere (0 : E) 1}
    {s V : Set (EuclideanSpace ℝ (Fin n))}

/-- Integration of the radial factor between zero and one, including `n = 0`. -/
theorem lintegral_radial_unit (n : ℕ) :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ n)) = (↑(n + 1) : ℝ≥0∞)⁻¹ := by
  have h := Measure.volumeIoiPow_apply_Iio n ⟨1, mem_Ioi.mpr zero_lt_one⟩
  rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ ↦ ENNReal.ofReal (r ^ n)),
    image_subtype_val_Ioi_Iio] at h
  simpa [one_div, ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < n + 1 by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one] using h

/-- Volume of a cone over a measurable parameter set. Only differentiability
and injectivity on the set and a.e. measurability of the density there are used. -/
theorem volume_cone_param (hd : finrank ℝ E = n + 1) (hs : MeasurableSet s)
    (hu : InjOn u s)
    (hdiff : ∀ y ∈ s, DifferentiableAt ℝ (fun x ↦ (u x : E)) y)
    (hJ : AEMeasurable (fun y ↦ surfaceJacobian (fderiv ℝ (fun x ↦ (u x : E)) y))
      (volume.restrict s)) :
    volume (Ioo (0 : ℝ) 1 • (Subtype.val '' (u '' s))) =
      (↑(n + 1) : ℝ≥0∞)⁻¹ *
        ∫⁻ y in s, ENNReal.ofReal (surfaceJacobian (fderiv ℝ (fun x ↦ (u x : E)) y)) := by
  let i : Fin (finrank ℝ E) ≃ Fin 1 ⊕ Fin n :=
    Fintype.equivOfCardEq (by simp [hd, Nat.add_comm])
  let e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
    ((stdOrthonormalBasis ℝ E).reindex i).repr.trans
      ((OrthonormalBasis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin n) ℝ)).repr.symm
  let c := e.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  have hc : MeasurePreserving c volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp _ _).comp e.measurePreserving
  let A := Ioo (0 : ℝ) 1 ×ˢ s
  have hA : MeasurableSet A := measurableSet_Ioo.prod hs
  let F : E → E := fun z ↦ (c z).1 • (u (c z).2 : E)
  have hcone : F '' (c ⁻¹' A) = Ioo (0 : ℝ) 1 • (Subtype.val '' (u '' s)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_smul.mpr ⟨_, hz.1, _, ⟨_, ⟨_, hz.2, rfl⟩, rfl⟩, rfl⟩
    · intro hx
      obtain ⟨r, hr, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩ := mem_smul.mp hx
      exact ⟨c.symm (r, y), by simpa only [mem_preimage, c.apply_symm_apply] using
        (show (r, y) ∈ A from ⟨hr, hy⟩), by simp [F]⟩
  have hnorm (z) (hz : z ∈ c ⁻¹' A) : ‖F z‖ = (c z).1 := by
    rw [show F z = _ from rfl, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere,
      mul_one, abs_of_pos hz.1.1]
  have hinj : InjOn F (c ⁻¹' A) := by
    intro z hz w hw heq
    have hr : (c z).1 = (c w).1 := (hnorm z hz).symm.trans
      ((congrArg norm heq).trans (hnorm w hw))
    apply c.injective
    refine Prod.ext hr (hu hz.2 hw.2 (Subtype.ext ?_))
    apply smul_right_injective E hz.1.1.ne'
    unfold F at heq
    rwa [← hr] at heq
  have hderiv (z) (hz : z ∈ c ⁻¹' A) :
      HasFDerivWithinAt F (fderiv ℝ F z) (c ⁻¹' A) z := by
    have hc' : DifferentiableAt ℝ (fun w ↦ c w) z := c.differentiableAt
    have hg := (hdiff _ hz.2).comp z hc'.snd
    have hf : DifferentiableAt ℝ F z := hc'.fst.smul hg
    exact hf.hasFDerivAt.hasFDerivWithinAt
  have hr : AEMeasurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ n))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by fun_prop
  rw [← hcone, ← lintegral_abs_det_fderiv_eq_addHaar_image volume (hc.measurable hA) hderiv hinj,
    ← lintegral_radial_unit, ← lintegral_prod_mul hr hJ.ennreal_ofReal, Measure.prod_restrict,
    ← hc.setLIntegral_comp_preimage_emb c.toHomeomorph.measurableEmbedding]
  apply setLIntegral_congr_fun (hc.measurable hA)
  intro z hz
  have he : |(fderiv ℝ F z).det| = _ :=
    abs_det_fderiv_cone e (u := u) z hz.1.1.le (hdiff _ hz.2)
  exact (congrArg ENNReal.ofReal he).trans (ENNReal.ofReal_mul (pow_nonneg hz.1.1.le _))

/-- The angular measure in a one-to-one C¹ parametrization is given by the
square root of the Gram determinant of its differential. The formula holds
even if the derivative degenerates or the parametrization has no global inverse. -/
theorem sphere_chart_density (hd : finrank ℝ E = n + 1)
    (hV : IsOpen V) (hu : InjOn u V)
    (hreg : ContDiffOn ℝ 1 (fun y ↦ (u y : E)) V)
    {C : Set (sphere (0 : E) 1)} (hC : MeasurableSet C) (hsub : C ⊆ u '' V) :
    (volume : Measure E).toSphere C =
      ∫⁻ y in V ∩ u ⁻¹' C, ENNReal.ofReal (surfaceJacobian (fderiv ℝ (fun x ↦ (u x : E)) y)) := by
  have hcu : ContinuousOn u V := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    hreg.continuousOn
  have hs : MeasurableSet (V ∩ u ⁻¹' C) := by
    have h := MeasurableSet.subtype_image hV.measurableSet
      ((continuousOn_iff_continuous_restrict.mp hcu).measurable hC)
    exact (Subtype.image_preimage_coe V (u ⁻¹' C)) ▸ h
  have hdif (y) (hy : y ∈ V ∩ u ⁻¹' C) :
      DifferentiableAt ℝ (fun x ↦ (u x : E)) y :=
    (hreg.contDiffAt (hV.mem_nhds hy.1)).differentiableAt one_ne_zero
  have hJ := continuous_surfaceJacobian.comp_continuousOn
    (hreg.continuousOn_fderiv_of_isOpen hV le_rfl)
  have hvol := volume_cone_param hd hs (hu.mono inter_subset_left) hdif
    ((hJ.mono inter_subset_left).aemeasurable hs)
  rw [image_inter_preimage, inter_eq_right.mpr hsub] at hvol
  rw [Measure.toSphere_apply' _ hC, hvol, hd, ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]

end Curvature
