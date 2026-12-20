import Curvature.Geometry.MetricExtension
import Curvature.Geometry.VectorFields

/-!
# Smooth normalization near a fixed nondegenerate form

First step in Lemma 75.7 (`st:fm109-2:frames`). Applying the local
inverse theorem to the congruence map gives a smooth normalizer at
the original Gram form. In particular a field of Gram forms whose
first derivative vanishes produces a change of basis with the same
property.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Chart.Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_factor (B : Form E) : ContDiff ℝ ∞ (factor B) := by
  let L : Lin (Form E) (Lin E E) := ContinuousLinearMap.compL ℝ E (Lin E ℝ) E B.inverse
  exact contDiff_const.add (L.contDiff.const_smul (1 / 2 : ℝ))

@[simp] theorem factor_zero (B : Form E) : factor B 0 = ContinuousLinearMap.id ℝ E := by
  ext u
  simp [factor]

/-- Every nearby symmetric form `Y` is carried back to `B` by one
smoothly varying invertible operator equal to the identity at `B`. -/
theorem smooth_normalizer [FiniteDimensional ℝ E] {B : Form E}
    (hB : B.IsInvertible) (hs : ∀ u v, B u v = B v u) :
    ∃ (O : Set (Form E)) (N : Form E → Lin E E), IsOpen O ∧ B ∈ O ∧
      ContDiffOn ℝ ∞ N O ∧ N B = ContinuousLinearMap.id ℝ E ∧
      ∀ Y ∈ O, (∀ u v, Y u v = Y v u) → ∀ u v, Y (N Y u) (N Y v) = B u v := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨e, he, h0, _, _, hE⟩ := smoothLocalInverse isOpen_univ (mem_univ 0)
    (smooth_perturb B).contDiffOn (by simp)
    (L := ContinuousLinearEquiv.refl ℝ _) (perturb_deriv_zero B)
  have he0 : e 0 = B := by rw [he, perturb_zero]
  have ht : B ∈ e.target := he0 ▸ e.map_source h0
  have h0' : e.symm B = 0 := by rw [← he0, e.left_inv h0]
  let P := factor B ∘ e.symm
  have hP : ContDiffOn ℝ ∞ P e.target := (smooth_factor B).comp_contDiffOn hE
  have hp0 : P B = ContinuousLinearMap.id ℝ E := by simp [P, h0']
  let O := e.target ∩ P ⁻¹' {L | L.IsInvertible}
  have ho : IsOpen O := hP.continuousOn.isOpen_inter_preimage e.open_target
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E))
  have hi : (P B).IsInvertible := by
    rw [hp0]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  refine ⟨O, fun Y => (P Y).inverse, ho, ⟨ht, hi⟩, ?_, ?_, ?_⟩
  · apply ho.contDiffOn_iff.mpr
    intro Y hY
    have hu : (P Y).IsInvertible := hY.2
    exact hu.contDiffAt_map_inverse.comp Y (hP.contDiffAt (e.open_target.mem_nhds hY.1))
  · simp only [hp0]
    ext u
    simpa only [hp0, ContinuousLinearMap.id_apply] using hi.inverse_apply_self u
  · intro Y hY hsymm u v
    have hu : (P Y).IsInvertible := hY.2
    have hXY : perturb B (e.symm Y) = Y := by rw [← he]; exact e.right_inv hY.1
    have hX := (perturb_symm_iff hB hs (e.symm Y)).mp (hXY.symm ▸ hsymm)
    have h (x z : E) : Y x z = B (P Y x) (P Y z) :=
      (congrArg (fun A : Form E => A x z) hXY.symm).trans (perturb_congruent hB hs hX x z)
    rw [h, hu.self_apply_inverse, hu.self_apply_inverse]

end Curvature.Chart.Form
