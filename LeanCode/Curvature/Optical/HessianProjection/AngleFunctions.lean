import Curvature.Optical.HessianProjection.Setting

/-!
# Angle functions of two normals

Lemma `st:PIV-B2:angles`. In the setting of `st:PIV-B2:setting` the function `q` is `s-1`, the `h`
of the text is `sinSq = 1-s²`, the length `θ` of `D = N-N'` is `gap`, the vector `D` is `diffN` and
`Π, Π'` are `projN` at the two angles. All identities follow from `|N| = |N'| = 1` and bilinearity.
-/

open Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ θ' : A}
    (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (hθ' : θ' ∈ O)
include hp

theorem s_symm : D.slice p (PhaseSlab.normal P p θ') (PhaseSlab.normal P p θ) = s P p θ θ' :=
  slice_symm D hp _ _

include hθ hθ'

/-- The pairings of `U, V` with the two normals and with themselves. -/
theorem angle_pairings :
    D.slice p (U P p θ θ') (PhaseSlab.normal P p θ') = 0 ∧
    D.slice p (V P p θ θ') (PhaseSlab.normal P p θ) = 0 ∧
    D.slice p (U P p θ θ') (PhaseSlab.normal P p θ) = sinSq P p θ θ' ∧
    D.slice p (V P p θ θ') (PhaseSlab.normal P p θ') = sinSq P p θ θ' ∧
    D.slice p (U P p θ θ') (U P p θ θ') = sinSq P p θ θ' ∧
    D.slice p (V P p θ θ') (V P p θ θ') = sinSq P p θ θ' := by
  have h₁ := PhaseSlab.normal_unit P hp hθ
  have h₂ := PhaseSlab.normal_unit P hp hθ'
  have h₃ := s_symm P (θ := θ) (θ' := θ') hp
  have h₄ : D.slice p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ') = s P p θ θ' := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [U,V,sinSq,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,h₁,h₂,h₃,h₄] <;> ring

/-- **Lemma** `st:PIV-B2:angles`, the scalar identities. -/
theorem angle_scalars :
    q P p θ θ' = -(1/2) * gap P p θ θ' ^ 2 ∧
    sinSq P p θ θ' = -q P p θ θ' * (1 + s P p θ θ') ∧
    sinSq P p θ θ' = 1/2 * gap P p θ θ' ^ 2 * (1 + s P p θ θ') ∧
    D.length p (U P p θ θ') ^ 2 = sinSq P p θ θ' ∧
    D.length p (V P p θ θ') ^ 2 = sinSq P p θ θ' := by
  obtain ⟨-,-,-,-,h₅,h₆⟩ := angle_pairings P hp hθ hθ'
  have hl (v : E) : D.length p v ^ 2 = D.slice p v v := by
    refine Real.sq_sqrt ?_
    rcases eq_or_ne v 0 with rfl | hv
    · exact (map_zero _).ge
    · exact (slice_pos D hp hv).le
  have hg : gap P p θ θ' ^ 2 = 2 - 2 * s P p θ θ' := by
    have h₁ := PhaseSlab.normal_unit P hp hθ
    have h₂ := PhaseSlab.normal_unit P hp hθ'
    have h₃ := s_symm P (θ := θ) (θ' := θ') hp
    have h₄ : D.slice p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ') = s P p θ θ' := rfl
    rw [gap,hl]
    simp only [diffN,map_sub,sub_apply,h₁,h₂,h₃,h₄]
    ring
  refine ⟨?_,?_,?_,(hl _).trans h₅,(hl _).trans h₆⟩
  · rw [hg,q]
    ring
  · rw [q,sinSq]
    ring
  · rw [hg,sinSq]
    ring

omit hp hθ hθ' in
/-- **Lemma** `st:PIV-B2:angles`, the relations between `U, V, D` and the normals. -/
theorem angle_vectors :
    U P p θ θ' = sinSq P p θ θ' • PhaseSlab.normal P p θ - s P p θ θ' • V P p θ θ' ∧
    V P p θ θ' = sinSq P p θ θ' • PhaseSlab.normal P p θ' - s P p θ θ' • U P p θ θ' ∧
    diffN P p θ θ' = U P p θ θ' + q P p θ θ' • PhaseSlab.normal P p θ' := by
  refine ⟨?_,?_,?_⟩ <;> simp only [U,V,diffN,sinSq,q] <;> module

/-- **Lemma** `st:PIV-B2:angles`, the projections to the two screens. -/
theorem angle_projections :
    projN P p θ (U P p θ θ') = -s P p θ θ' • V P p θ θ' ∧
    projN P p θ (V P p θ θ') = V P p θ θ' ∧
    projN P p θ' (U P p θ θ') = U P p θ θ' ∧
    projN P p θ' (V P p θ θ') = -s P p θ θ' • U P p θ θ' ∧
    projN P p θ (PhaseSlab.normal P p θ') = V P p θ θ' ∧
    projN P p θ' (PhaseSlab.normal P p θ) = U P p θ θ' := by
  obtain ⟨h₁,h₂,h₃,h₄,-,-⟩ := angle_pairings P hp hθ hθ'
  obtain ⟨hU,hV,-⟩ := angle_vectors (p := p) (θ := θ) (θ' := θ') P
  refine ⟨?_,projN_eq P h₂,projN_eq P h₁,?_,?_,rfl⟩
  · rw [projN_apply,h₃]
    nth_rewrite 1 [hU]
    module
  · rw [projN_apply,h₄]
    nth_rewrite 1 [hV]
    module
  · rw [projN_apply,s_symm P hp]
    rfl

/-- The function `1-s²` vanishes exactly where the normals are parallel. -/
theorem sinSq_zero : sinSq P p θ θ' = 0 ↔
    PhaseSlab.normal P p θ = PhaseSlab.normal P p θ' ∨
      PhaseSlab.normal P p θ = -PhaseSlab.normal P p θ' := by
  have h₂ := PhaseSlab.normal_unit P hp hθ'
  constructor
  · intro h
    have h₀ : U P p θ θ' = 0 := by
      by_contra hU
      exact (slice_pos D hp hU).ne' ((angle_pairings P hp hθ hθ').2.2.2.2.1.trans h)
    have h₁ : PhaseSlab.normal P p θ = s P p θ θ' • PhaseSlab.normal P p θ' := sub_eq_zero.mp h₀
    have h₃ : s P p θ θ' ^ 2 = 1 := (sub_eq_zero.mp h).symm
    rcases sq_eq_one_iff.mp h₃ with hs | hs
    · exact .inl (h₁.trans (by rw [hs,one_smul]))
    · exact .inr (h₁.trans (by rw [hs,neg_one_smul]))
  · rintro (h | h) <;> rw [sinSq,s,h]
    · rw [h₂]
      norm_num
    · rw [map_neg,neg_apply,h₂]
      norm_num

end Curvature.Optical.Canonical
