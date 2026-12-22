import Curvature.Geometry.OrientedVolume.Formula

/-!
# Normalization and pointwise uniqueness

For `st:fm010-3:volume-form`, adjust a spatial orthonormal basis to
the positive orientation. Inserting the unit normal cancels the lapse
in the positive product-basis formula. One such evaluation determines
an alternating four-form on the entire tangent fibre.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Real
noncomputable section

namespace Curvature.NormalFoliation.OrientedVolume

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {I : Opens ℝ}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

variable (d : Data (E := E) I M) (b : Basis (Fin 3) ℝ E) (a : PositiveAtlas E M)

theorem exists_positive_ortho (q : I × M) :
    ∃ f : Basis (Fin 3) ℝ (TangentSpace S q.2), Positive b a f ∧
      Observer.OrthoFrame (d.h q.1 q.2).toBilinForm f := by
  letI := tangent_finite S q.2
  let o := (spatial b a q.2).orientation
  have hh := d.riemannian q.1 q.1.property
  have hd := (finrank_eq_card_basis (spatial b a q.2)).trans (Fintype.card_fin 3)
  obtain ⟨f,hf⟩ := exists_ortho_frame (B := (d.h q.1 q.2).toBilinForm)
    (hh.symm q.2) (hh.positive q.2) hd
  refine ⟨f.adjustToOrientation o, (positive_iff b a _).mpr (f.orientation_adjustToOrientation o),
    fun i j => ?_⟩
  have hform (i j) : d.h q.1 q.2 (f i) (f j) = if i = j then 1 else 0 := hf i j
  by_cases h : i = j
  · subst j
    rcases f.adjustToOrientation_apply_eq_or_eq_neg o i with e | e <;> simp [e,hform]
  · rcases f.adjustToOrientation_apply_eq_or_eq_neg o i with ei | ei <;>
      rcases f.adjustToOrientation_apply_eq_or_eq_neg o j with ej | ej <;> simp [ei,ej,hform,h]

/-- Insert the spatial basis by the differential of the spatial inclusion. -/
def frame (q : I × M) (f : Basis (Fin 3) ℝ (TangentSpace S q.2)) : Fin 4 → TangentSpace A q :=
  Fin.cons (d.T q) (fun i => mfderiv S A (fun x => (q.1,x)) q.2 (f i))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem frame_det (q : I × M) (f : Basis (Fin 3) ℝ (TangentSpace S q.2)) :
    (productBasis q f).det (frame d q f) = (d.lapseValue q)⁻¹ := by
  have he : frame d q f = Fin.cons ((d.lapseValue q)⁻¹,0) (fun i => (0,f i)) := by
    funext j
    cases j using Fin.cases with
    | zero =>
      simp only [frame,Fin.cons_zero]
      change ((d.lapseValue q)⁻¹ * 1, (d.lapseValue q)⁻¹ • (0 : TangentSpace S q.2)) = _
      rw [mul_one,smul_zero]
      rfl
    | succ i => simp only [frame,Fin.cons_succ,leaf_deriv]
  rw [he]
  exact (det_cons f _ f).trans (by rw [Basis.det_self,mul_one])

theorem normalized (q : I × M) {f : Basis (Fin 3) ℝ (TangentSpace S q.2)}
    (hp : Positive b a f) (hf : Observer.OrthoFrame (d.h q.1 q.2).toBilinForm f) :
    volume d b a q (frame d q f) = 1 := by
  have he : (d.h q.1 q.2).toBilinForm.toMatrix f = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,Matrix.one_apply]
    exact hf i j
  rw [on_basis d b a q hp,he,Matrix.det_one,Real.sqrt_one,mul_one,frame_det,
    mul_inv_cancel₀ (d.lapse_pos q).ne']

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem eq_of_frame (q : I × M) (f : Basis (Fin 3) ℝ (TangentSpace S q.2))
    {η ε : AlternatingMap ℝ (TangentSpace A q) ℝ (Fin 4)}
    (h : η (frame d q f) = ε (frame d q f)) : η = ε := by
  let B := productBasis q f
  have hη := η.eq_smul_basis_det B
  have hε := ε.eq_smul_basis_det B
  rw [hη,hε,AlternatingMap.smul_apply,AlternatingMap.smul_apply,smul_eq_mul,smul_eq_mul,
    frame_det] at h
  rw [hη,hε,mul_right_cancel₀ (inv_ne_zero (d.lapse_pos q).ne') h]

theorem unique_at (q : I × M) (η : AlternatingMap ℝ (TangentSpace A q) ℝ (Fin 4))
    (h : ∀ f : Basis (Fin 3) ℝ (TangentSpace S q.2), Positive b a f →
      Observer.OrthoFrame (d.h q.1 q.2).toBilinForm f → η (frame d q f) = 1) :
    η = volume d b a q := by
  obtain ⟨f,hf,hg⟩ := exists_positive_ortho d b a q
  exact eq_of_frame d q f ((h f hf hg).trans (normalized d b a q hf hg).symm)

end Curvature.NormalFoliation.OrientedVolume
