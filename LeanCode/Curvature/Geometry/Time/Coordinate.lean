import Curvature.Geometry.LocalInverse

/-!
# A smooth scalar as the time coordinate

Lemma 137.20 (`st:fm208-1:time-coordinate`). The open inverse is
constructed for the ambient extension. Its equation holds for the
original function exactly where agreement on the allowed side applies.
-/

open Set
open scoped ContDiff
noncomputable section

namespace Curvature.Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} {p : ℝ × E} {F : ℝ × E → ℝ}

/-- The differential is triangular with the identity on the space
factor. Vanishing second component forces a kernel vector to lie on
the first coordinate line. -/
theorem coordinate_injective (hf : DifferentiableAt ℝ F p)
    (hne : fderiv ℝ F p (1,0) ≠ 0) :
    Function.Injective (fderiv ℝ (fun z => (F z,z.2)) p) := by
  rw [(hf.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv, injective_iff_map_eq_zero]
  rintro ⟨v,y⟩ h
  have hy : y = 0 := congrArg Prod.snd h
  subst y
  have hv : fderiv ℝ F p (v,0) = 0 := congrArg Prod.fst h
  have he : v • ((1,0) : ℝ × E) = (v,0) := by simp [Prod.smul_mk]
  rw [← he,map_smul,smul_eq_mul] at hv
  rw [(mul_eq_zero.mp hv).resolve_right hne]
  rfl

/-- The last clause is simultaneous for all restrictions of the ambient
extension, including the closed half-chart at a boundary point. -/
theorem time_coordinate [FiniteDimensional ℝ E]
    (ho : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ F U)
    (hne : fderiv ℝ F p (1,0) ≠ 0) :
    ∃ (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (f : ℝ × E → ℝ),
      (⇑e = fun z => (F z,z.2)) ∧ p ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ f e.target ∧
      (∀ z ∈ e.target, e.symm z = (f z,z.2) ∧ F (f z,z.2) = z.1) ∧
      (∀ (A : Set (ℝ × E)) (G : ℝ × E → ℝ), EqOn G F (A ∩ U) →
        ∀ z ∈ e.target, e.symm z ∈ A → G (f z,z.2) = z.1) := by
  have hi := coordinate_injective
    ((hf.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)) hne
  obtain ⟨e,he,hp',hs,hd,hd'⟩ := smoothLocalInverse_of_injective ho hp
    (hf.prodMk contDiff_snd.contDiffOn) (by simp) hi
  let f : ℝ × E → ℝ := fun z => (e.symm z).1
  have heq (z : ℝ × E) (hz : z ∈ e.target) :
      e.symm z = (f z,z.2) ∧ F (f z,z.2) = z.1 := by
    have h := e.right_inv hz
    rw [he] at h
    have h₂ := congrArg Prod.snd h
    have hi : e.symm z = (f z,z.2) := Prod.ext rfl h₂
    exact ⟨hi,by rw [← hi]; exact congrArg Prod.fst h⟩
  refine ⟨e,f,he,hp',hs,hd,hd',hd'.fst,heq,?_⟩
  intro A G h z hz ha
  rw [← (heq z hz).1,h ⟨ha,hs (e.map_target hz)⟩,(heq z hz).1,(heq z hz).2]

end Curvature.Time
