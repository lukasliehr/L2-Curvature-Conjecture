import Curvature.Calculus.RestrictedSubstitution
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Coordinate substitution in Lebesgue integrals

Lemma `st:xb-115:substitution`. A `C¹` diffeomorphism between open sets is an
open partial homeomorphism that is `C¹` in both directions. On an interval a
nowhere vanishing derivative has one sign, so the function is injective, and
its inverse is `C¹` on the open image.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.AngularCutoff.Substitution

section Euclidean

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : OpenPartialHomeomorph E E} {B : Set E}

/-- The image of a Borel subset of the source is Borel. -/
theorem image_measurable (hs : B ⊆ Φ.source) (hB : MeasurableSet B) : MeasurableSet (Φ '' B) :=
  hB.image_of_continuousOn_injOn (Φ.continuousOn.mono hs) (Φ.injOn.mono hs)

/-- Substitution for extended nonnegative and for Bochner integrals. A complex
target is used through its underlying real space. -/
theorem integrals (hf : ContDiffOn ℝ 1 Φ Φ.source) (hs : B ⊆ Φ.source) (hB : MeasurableSet B) :
    (∀ g : E → ℝ≥0∞, ∫⁻ y in Φ '' B, g y =
      ∫⁻ x in B, ENNReal.ofReal |(fderiv ℝ Φ x).det| * g (Φ x)) ∧
    ∀ F : E → G, IntegrableOn F (Φ '' B) →
      IntegrableOn (fun x => |(fderiv ℝ Φ x).det| • F (Φ x)) B ∧
      ∫ y in Φ '' B, F y = ∫ x in B, |(fderiv ℝ Φ x).det| • F (Φ x) := by
  refine ⟨fun g => ?_, fun F hF => ?_⟩
  · exact (RestrictedSubstitution.borel (μ := volume) hf hs hB.nullMeasurableSet g
      (0 : E → ℝ)).1.symm
  · obtain ⟨-, h₁, h₂⟩ := RestrictedSubstitution.borel (μ := volume) hf hs
      hB.nullMeasurableSet 0 F
    exact ⟨h₁.mp hF, h₂.symm⟩

/-- Borel null sets correspond in both directions. -/
theorem null_sets (hf : ContDiffOn ℝ 1 Φ Φ.source) (hi : ContDiffOn ℝ 1 Φ.symm Φ.target) :
    (∀ B ⊆ Φ.source, MeasurableSet B → volume B = 0 →
      MeasurableSet (Φ '' B) ∧ volume (Φ '' B) = 0) ∧
    ∀ B ⊆ Φ.target, MeasurableSet B → volume B = 0 →
      MeasurableSet (Φ.symm '' B) ∧ volume (Φ.symm '' B) = 0 := by
  obtain ⟨-, h₁, -, h₂⟩ := RestrictedSubstitution.images (μ := volume) hf hi
  exact ⟨fun B hs hB h => ⟨image_measurable hs hB, h₁ B hs h⟩,
    fun B hs hB h => ⟨image_measurable (Φ := Φ.symm) hs hB, h₂ B hs h⟩⟩

end Euclidean

/-- A `C¹` function on an open interval with nowhere vanishing derivative is a
`C¹` diffeomorphism onto its open image, with substitution factor `|h'|`. -/
theorem interval {I : Set ℝ} (ho : IsOpen I) (hc : I.OrdConnected) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h I) (hd : ∀ x ∈ I, deriv h x ≠ 0) :
    IsOpen (h '' I) ∧ ∃ Φ : OpenPartialHomeomorph ℝ ℝ, ⇑Φ = h ∧ Φ.source = I ∧
      Φ.target = h '' I ∧ ContDiffOn ℝ 1 Φ Φ.source ∧ ContDiffOn ℝ 1 Φ.symm Φ.target ∧
      ∀ x ∈ I, |(fderiv ℝ Φ x).det| = |deriv h x| := by
  have hD (x) (hx : x ∈ I) : HasDerivAt h (deriv h x) x :=
    ((hh.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  have hi : InjOn h I := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hc.convex
      (fun x hx => (hD x hx).hasDerivWithinAt) hd with hs | hs
    · exact (strictAntiOn_of_deriv_neg hc.convex hh.continuousOn
        fun x hx => hs x (interior_subset hx)).injOn
    · exact (strictMonoOn_of_deriv_pos hc.convex hh.continuousOn
        fun x hx => hs x (interior_subset hx)).injOn
  have hO : IsOpenMap (I.restrict h) := by
    intro W hW
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
    have he : I.restrict h '' (Subtype.val ⁻¹' W') = h '' (I ∩ W') := by
      rw [← Subtype.image_preimage_coe, image_image]
      rfl
    rw [he, isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    have hs : HasStrictDerivAt h (deriv h x) x :=
      (hh.contDiffAt (ho.mem_nhds hx.1)).hasStrictDerivAt one_ne_zero
    rw [← hs.map_nhds_eq (hd x hx.1)]
    exact image_mem_map ((ho.inter hW').mem_nhds hx)
  let Φ := OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv h I)
    hh.continuousOn hO ho
  have hΦ : ⇑Φ = h := rfl
  have ht : Φ.target = h '' I := rfl
  refine ⟨ht ▸ Φ.open_target, Φ, hΦ, rfl, ht, hh, ?_, fun x hx => ?_⟩
  · intro y hy
    have hx : Φ.symm y ∈ I := Φ.map_target hy
    exact (Φ.contDiffAt_symm_deriv (hd _ hx) hy (hD _ hx)
      (hh.contDiffAt (ho.mem_nhds hx))).contDiffWithinAt
  · rw [hΦ, (hD x hx).hasFDerivAt.fderiv, ContinuousLinearMap.det]
    simp [LinearMap.det_ring]

end Curvature.AngularCutoff.Substitution
