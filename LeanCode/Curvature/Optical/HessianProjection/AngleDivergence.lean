import Curvature.Optical.HessianProjection.AngleFields

/-!
# The derivative of s along U, the divergence of U and its acceleration

Lemmas `st:PIV-B2:Us-lemma` and `st:PIV-B2:acceleration-lemma`. Here `σ = U(s)` is `sigma`, the
traces are traces of the endomorphisms of `Θ` and `Θ'` for the slice metric, and
`A_U = Π'∇_UU` is `acceleration`.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) (p : ℝ × M) (θ θ' : A)

/-- `σ = U(s)`. -/
def sigma : ℝ := diff J (fun q => s P q θ θ') p ((0:ℝ),U P p θ θ')

/-- The projected acceleration `A_U = Π'∇_UU` on the primed level. -/
def acceleration : E := screenNabla P p θ' (fun q => U P q θ θ') (U P p θ θ')

/-- The trace of a spatial two-tensor for the slice metric. -/
def formTrace (D : NormalSlab J E M) (p : ℝ × M) (B : Form E) : ℝ :=
  LinearMap.trace ℝ E (endo D p B).toLinearMap

variable {p θ θ'} [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]
    (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (hθ' : θ' ∈ O)
include hp hθ hθ'

/-- `Θ(U,U) = s²Θ(V,V)` and `ΘU = -sΘV`. -/
theorem theta_U : endo D p (Theta P p θ) (U P p θ θ') =
      -s P p θ θ' • endo D p (Theta P p θ) (V P p θ θ') ∧
    Theta P p θ (U P p θ θ') (U P p θ θ') =
      s P p θ θ' ^ 2 * Theta P p θ (V P p θ θ') (V P p θ θ') := by
  obtain ⟨b₁,b₂,-,-,-,-⟩ := angle_projections P hp hθ hθ'
  refine ⟨?_,?_⟩
  · rw [endo_theta P hp hθ,endo_theta P hp hθ,b₁,b₂,map_smul]
  · rw [← (extended P hp hθ (U P p θ θ') (U P p θ θ')).2.2.1,b₁]
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring

/-- The values of `∇N` see only the part `V` of `N'`, and those of `∇N'` only the part `U` of
`N`. -/
theorem nablaN_other (Y : E) :
    D.slice p (nablaN P p θ Y) (PhaseSlab.normal P p θ') =
      D.slice p (nablaN P p θ Y) (V P p θ θ') ∧
    D.slice p (PhaseSlab.normal P p θ) (nablaN P p θ' Y) =
      D.slice p (nablaN P p θ' Y) (U P p θ θ') := by
  obtain ⟨-,-,-,-,b₅,b₆⟩ := angle_projections P hp hθ hθ'
  refine ⟨?_,(slice_symm D hp _ _).trans ?_⟩
  · rw [← b₅]
    exact (pair_projN P (nablaN_normal P hp hθ Y) _).symm
  · rw [← b₆]
    exact (pair_projN P (nablaN_normal P hp hθ' Y) _).symm

/-- **Lemma** `st:PIV-B2:Us-lemma`, the derivative of `s` along `U`. -/
theorem sigma_eq : sigma P p θ θ' = sinSq P p θ θ' * D.slice p (alpha P p θ) (V P p θ θ') -
      s P p θ θ' * Theta P p θ (V P p θ θ') (V P p θ θ') +
        Theta P p θ' (U P p θ θ') (U P p θ θ') ∧
    sigma P p θ θ' = -Twist P p θ θ' (U P p θ θ') (U P p θ θ') +
      s P p θ θ' * q P p θ θ' * Theta P p θ (V P p θ θ') (V P p θ θ') +
        sinSq P p θ θ' * D.slice p (alpha P p θ) (V P p θ θ') := by
  obtain ⟨c₁,c₂,-,-⟩ := angle_derivatives P hp hθ hθ'
  obtain ⟨d₁,d₂⟩ := nablaN_other P hp hθ hθ' (U P p θ θ')
  have h : sigma P p θ θ' = sinSq P p θ θ' * D.slice p (alpha P p θ) (V P p θ θ') -
      s P p θ θ' * Theta P p θ (V P p θ θ') (V P p θ θ') +
        Theta P p θ' (U P p θ θ') (U P p θ θ') := by
    refine (s_derivative P hp hθ hθ' _).trans ?_
    rw [d₁,d₂,c₁,c₂,map_sub,map_smul,map_smul,sub_apply,smul_apply,smul_apply,endo_pair hp,
      endo_pair hp]
    rfl
  refine ⟨h,h.trans ?_⟩
  have ht : Twist P p θ θ' (U P p θ θ') (U P p θ θ') =
      Theta P p θ (U P p θ θ') (U P p θ θ') - Theta P p θ' (U P p θ θ') (U P p θ θ') := rfl
  rw [ht,(theta_U P hp hθ hθ').2,q]
  ring

/-- `N'(s) = Θ(V,V) + sα·V + α'·U`. -/
theorem s_normal : diff J (fun q => s P q θ θ') p ((0:ℝ),PhaseSlab.normal P p θ') =
    Theta P p θ (V P p θ θ') (V P p θ θ') +
      s P p θ θ' * D.slice p (alpha P p θ) (V P p θ θ') +
        D.slice p (alpha P p θ') (U P p θ θ') := by
  obtain ⟨-,-,c₃,-⟩ := angle_derivatives P hp hθ hθ'
  obtain ⟨d₁,d₂⟩ := nablaN_other P hp hθ hθ' (PhaseSlab.normal P p θ')
  refine (s_derivative P hp hθ hθ' _).trans ?_
  rw [d₁,d₂,c₃,map_add,map_smul,add_apply,smul_apply,endo_pair hp]
  rfl

omit hθ' in
/-- `tr ∇N = tr Θ`, since `α` is orthogonal to `N`. -/
theorem trace_nablaN : LinearMap.trace ℝ E (nablaN P p θ).toLinearMap =
    formTrace D p (Theta P p θ) := by
  obtain ⟨h,-,h₀,-⟩ := normal_derivatives P hp hθ
  have he : (nablaN P p θ).toLinearMap = (endo D p (Theta P p θ)).toLinearMap +
      (D.slice p (PhaseSlab.normal P p θ)).toLinearMap.smulRight (alpha P p θ) :=
    LinearMap.ext fun Y => by
      rw [LinearMap.add_apply,LinearMap.smulRight_apply]
      change nablaN P p θ Y = endo D p (Theta P p θ) Y +
        D.slice p (PhaseSlab.normal P p θ) Y • alpha P p θ
      rw [slice_symm D hp (PhaseSlab.normal P p θ) Y]
      exact h Y
  rw [he,map_add,LinearMap.trace_smulRight]
  change _ + D.slice p (PhaseSlab.normal P p θ) (alpha P p θ) = _
  rw [slice_symm D hp,h₀,add_zero]
  rfl

/-- **Lemma** `st:PIV-B2:Us-lemma`, the divergence of `U`. -/
theorem divergence_U : sliceDiv D (fun q => U P q θ θ') p =
    formTrace D p (Theta P p θ) - s P p θ θ' * formTrace D p (Theta P p θ') -
      s P p θ θ' * D.slice p (alpha P p θ) (V P p θ θ') -
        Theta P p θ (V P p θ θ') (V P p θ θ') - D.slice p (alpha P p θ') (U P p θ θ') := by
  have he : ((covE D p fun q => U P q θ θ').comp (.inr ℝ ℝ E)).toLinearMap =
      (nablaN P p θ).toLinearMap -
        (((diff J (fun q => s P q θ θ') p).comp (.inr ℝ ℝ E)).toLinearMap.smulRight
          (PhaseSlab.normal P p θ') + s P p θ θ' • (nablaN P p θ').toLinearMap) :=
    LinearMap.ext fun Y => U_derivative P hp hθ hθ' Y
  rw [sliceDiv_trace hp (smooth_U P hθ hθ'),he,map_sub,map_add,map_smul,
    LinearMap.trace_smulRight,trace_nablaN P hp hθ,trace_nablaN P hp hθ']
  change _ - (diff J (fun q => s P q θ θ') p ((0:ℝ),PhaseSlab.normal P p θ') + _) = _
  rw [s_normal P hp hθ hθ',smul_eq_mul]
  ring

/-- **Lemma** `st:PIV-B2:acceleration-lemma`. The field `U` is tangent to the primed level. -/
theorem acceleration_eq : D.slice p (U P p θ θ') (PhaseSlab.normal P p θ') = 0 ∧
    acceleration P p θ θ' = sinSq P p θ θ' • projN P p θ' (alpha P p θ) +
      projN P p θ' (endo D p (Twist P p θ θ') (U P p θ θ')) -
        q P p θ θ' • endo D p (Theta P p θ') (U P p θ θ') := by
  obtain ⟨c₁,c₂,-,-⟩ := angle_derivatives P hp hθ hθ'
  refine ⟨(angle_pairings P hp hθ hθ').1,?_⟩
  have h₀ : projN P p θ' (PhaseSlab.normal P p θ') = 0 := by
    rw [projN_apply P,PhaseSlab.normal_unit P hp hθ',one_smul,sub_self]
  have h₁ : projN P p θ' (endo D p (Theta P p θ') (U P p θ θ')) =
      endo D p (Theta P p θ') (U P p θ θ') := by
    rw [← c₂]
    exact projN_eq P (nablaN_normal P hp hθ' _)
  have h₂ : endo D p (Twist P p θ θ') (U P p θ θ') =
      endo D p (Theta P p θ) (U P p θ θ') - endo D p (Theta P p θ') (U P p θ θ') :=
    map_sub (D.slice p).inverse _ _
  change projN P p θ' (covE D p (fun q => U P q θ θ') ((0:ℝ),U P p θ θ')) = _
  rw [U_derivative P hp hθ hθ',c₁,c₂,h₂,(theta_U P hp hθ hθ').1]
  simp only [map_sub,map_add,map_smul,h₀,h₁,q]
  module

end Curvature.Optical.Canonical
