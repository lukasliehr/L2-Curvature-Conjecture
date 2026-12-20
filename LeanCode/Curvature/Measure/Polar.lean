import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean polar measure

Part 1, Lemma 4.15 (`st:fm004-1:polar-measure`). The angular measure is
`volume.toSphere`, defined by cones. The radial measure on the open ray
is `Measure.volumeIoiPow (finrank ℝ E - 1)`. The chart density is proved
in `Curvature.Measure.PolarChart`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal Pointwise

namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The angular measure of a Borel set is the dimension times the volume
of its cone between radii zero and one. The total mass is positive and finite. -/
theorem sphere_cone_and_mass [Nontrivial E] {C : Set (sphere (0 : E) 1)}
    (hC : MeasurableSet C) :
    (volume : Measure E).toSphere C =
      finrank ℝ E * volume (Ioo (0 : ℝ) 1 • (Subtype.val '' C)) ∧
    (volume : Measure E).toSphere univ = finrank ℝ E * volume (ball (0 : E) 1) ∧
    0 < (volume : Measure E).toSphere univ ∧ (volume : Measure E).toSphere univ < ∞ := by
  refine ⟨volume.toSphere_apply' hC, volume.toSphere_apply_univ, ?_, measure_lt_top _ _⟩
  rw [pos_iff_ne_zero, Ne, Measure.measure_univ_eq_zero]
  exact volume.toSphere_ne_zero

/-- Polar coordinates send the radial measure times the sphere measure to
the entire ambient volume. The puncture at the origin has measure zero. -/
theorem measurePreserving_polar (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    MeasurePreserving
      (fun p : Ioi (0 : ℝ) × sphere (0 : E) 1 ↦ p.1.val • p.2.val)
      ((Measure.volumeIoiPow (finrank ℝ E - 1)).prod (volume : Measure E).toSphere)
      volume := by
  have hi : MeasurePreserving (Subtype.val : ({0}ᶜ : Set E) → E)
      (volume.comap Subtype.val) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe (measurableSet_singleton _).compl]
    exact Measure.restrict_eq_self_of_ae_mem (by simp [ae_iff])
  have hs := MeasurePreserving.symm (homeomorphUnitSphereProd E).toMeasurableEquiv
    (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  exact hi.comp (hs.comp Measure.measurePreserving_swap)

/-- In dimension one, every unit vector spans the whole space and its
open cone is an isometric image of the interval `(0,1)`. -/
theorem sphere_singleton_of_finrank_one (hd : finrank ℝ E = 1)
    (x : sphere (0 : E) 1) : (volume : Measure E).toSphere {x} = 1 := by
  have hspan : Submodule.span ℝ {(x : E)} = ⊤ := by
    rw [Submodule.span_singleton_eq_top_iff]
    exact exists_smul_eq_of_finrank_eq_one hd (ne_zero_of_mem_unit_sphere x)
  let e : ℝ ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.toSpanUnitSingleton (x : E) (norm_eq_of_mem_sphere x)).trans
      (LinearIsometryEquiv.ofTop E _ hspan)
  rw [Measure.toSphere_apply' _ (measurableSet_singleton _), hd, Nat.cast_one, one_mul,
    image_singleton, smul_singleton]
  change volume (e '' Ioo (0 : ℝ) 1) = 1
  rw [← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding,
    preimage_image_eq _ e.injective, Real.volume_Ioo]
  simp

/-- The angular measure in dimension one counts the two unit vectors. -/
theorem sphere_measure_eq_count_of_finrank_one (hd : finrank ℝ E = 1) :
    (volume : Measure E).toSphere = Measure.count := by
  haveI : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank ℝ E)
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr zero_le_one
  have hvn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have hsub : sphere (0 : E) 1 ⊆ {v, -v} := by
    intro x hx
    obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one hd
      (norm_ne_zero_iff.mp (hvn ▸ one_ne_zero : ‖v‖ ≠ 0)) x
    have ht : |t| = 1 := by simpa [norm_smul, hvn] using mem_sphere_zero_iff_norm.mp hx
    rcases (abs_eq zero_le_one).mp ht with rfl | rfl <;> simp
  haveI : Countable (sphere (0 : E) 1) :=
    countable_coe_iff.mpr ((Set.finite_singleton (-v)).insert v |>.subset hsub).countable
  exact Measure.ext_of_singleton fun x ↦
    (sphere_singleton_of_finrank_one hd x).trans (Measure.count_singleton x).symm

end Curvature
