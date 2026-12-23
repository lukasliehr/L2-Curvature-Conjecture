import Curvature.Optical.Lapse.FixedExterior.Field
import Curvature.Optical.PhaseSlab.AngularCommute

/-!
# The scalar and the vector case of the exterior operator

Input for `st:lapse:fixed-exterior:bound`. In rank zero the operator is the complex valued integral
with the symbol `q □u β^m` and its length is the absolute value. In rank one it represents the
complexified vector field with the symbol `q □u β^m N`, and its squared length is the sum of the
squared moduli of the three components in the frame `(e_i)`, the Hermitian length of `g(t)`. A
global phase restricts to a phase on the exterior chart.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open AngularGeometry
open AngularGeometry.NormalSlab hiding region volume
open SlabCalculus hiding first
open Angular (Space Sphere)
open PhaseSlab (size size_sq size_nonneg exists_observer_frame directionPhase_smooth)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] {J : Time.Domain}
    {D : NormalSlab J Space M} {χ : OpenPartialHomeomorph M Space} {u : ℝ × M × Sphere → ℝ}
    {R₀ s₀ s₁ : ℝ} {p : ℝ × M} {q : M → ℂ} {h : Space → ℂ} {m : ℕ}

/-- The length of a tensor of rank zero is the absolute value. -/
theorem size_scalar (hp : p.1 ∈ J.carrier) (F : (ℝ × Space) [×0]→L[ℝ] ℂ) :
    size D p F = ‖F ![]‖ := by
  obtain ⟨b,hb⟩ := exists_observer_frame D hp
  refine (sq_eq_sq₀ (size_nonneg D F) (norm_nonneg _)).mp ?_
  rw [size_sq D hp hb,Fintype.sum_unique]
  exact congrArg (fun v => ‖F v‖ ^ 2) (Subsingleton.elim _ _)

/-- A global phase gives a phase on the exterior chart. -/
theorem ExteriorPhase.of_positive
    (P : PositivePhase D (EuclideanSpace ℝ (Fin 2)) (univ : Set Sphere))
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ M) (hr : χ.target = outside R₀) :
    ExteriorPhase D χ P.u R₀ where
  chart := hχ
  range := hr
  smooth := jointOn_iff.mpr ((directionPhase_smooth P hχ).mono fun _ hz =>
    ⟨mem_patchK.mpr hz.1,hz.2⟩)
  equation := fun p hp _ θ => P.equation p hp θ (mem_univ _)
  positive := fun p hp _ θ => P.positive p hp θ (mem_univ _)

namespace ExteriorPhase
variable [IsManifold 𝓘(ℝ,Space) ∞ M] [T2Space M] (P : ExteriorPhase D χ u R₀)
include P

/-- The scalar operator. -/
theorem operator_scalar (hq : ∀ x, q x ≠ 0 → x ∈ χ.source) (d : AnnulusDatum s₀ s₁ h) (m : ℕ)
    (hp : p.1 ∈ J.carrier) : operator D u q m 0 h p ![] =
      synthesis (fun θ => u (p.1,p.2,θ)) (scalarSymbol D u q m p) h := by
  rw [P.operator_apply hq d m 0 hp]
  refine congrArg (fun a => synthesis _ a h) (funext fun θ => ?_)
  change scalarSymbol D u q m p θ • power 0 _ _ = _
  rw [power_apply,Finset.univ_eq_empty,Finset.prod_empty,Complex.ofReal_one,smul_eq_mul,mul_one]

/-- The vector valued operator, paired with a vector. -/
theorem operator_vector (hq : ∀ x, q x ≠ 0 → x ∈ χ.source) (d : AnnulusDatum s₀ s₁ h) (m : ℕ)
    (hp : p.1 ∈ J.carrier) (X : ℝ × Space) : operator D u q m 1 h p ![X] =
      synthesis (fun θ => u (p.1,p.2,θ)) (fun θ => scalarSymbol D u q m p θ *
        (D.metric p (opticalNormal D u p θ) X : ℂ)) h := by
  rw [P.operator_apply hq d m 1 hp]
  refine congrArg (fun a => synthesis _ a h) (funext fun θ => ?_)
  change scalarSymbol D u q m p θ • power 1 _ _ = _
  rw [power_apply,Fin.prod_univ_one,smul_eq_mul]
  rfl

/-- The Hermitian length of the vector valued operator. -/
theorem vector_length (hq : ∀ x, q x ≠ 0 → x ∈ χ.source) (d : AnnulusDatum s₀ s₁ h) (m : ℕ)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) :
    size D p (operator D u q m 1 h p) ^ 2 = ∑ i : Fin 3, ‖synthesis (fun θ => u (p.1,p.2,θ))
      (fun θ => scalarSymbol D u q m p θ * (normalComponent D χ u i p θ : ℂ)) h‖ ^ 2 := by
  have h1 (i : Fin 4) : operator D u q m 1 h p (fun _ => slabFrame D χ p i) =
      synthesis (fun θ => u (p.1,p.2,θ)) (fun θ => scalarSymbol D u q m p θ *
        (((Fin.cons 0 fun i => normalComponent D χ u i p θ) : Fin 4 → ℝ) i : ℂ)) h := by
    rw [P.operator_apply hq d m 1 hp]
    refine congrArg (fun a => synthesis _ a h) (funext fun θ => ?_)
    refine (symbol_component D χ u q m (fun _ : Fin 1 => i) p θ).trans ?_
    rw [weight,Fin.prod_univ_one]
  rw [P.size_components hp hx,← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp,
    Fin.sum_univ_succ]
  have h2 (i : Fin 4) : (fun k => slabFrame D χ p ((Equiv.funUnique (Fin 1) (Fin 4)).symm i k)) =
      fun _ => slabFrame D χ p i := rfl
  simp only [h2,h1,Fin.cons_zero,Fin.cons_succ]
  have h3 : synthesis (fun θ => u (p.1,p.2,θ))
      (fun θ => scalarSymbol D u q m p θ * ((0:ℝ) : ℂ)) h = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun ξ => ?_)
    simp only [integrand,Complex.ofReal_zero,mul_zero,smul_zero,ite_self]
    rfl
  rw [h3,norm_zero,zero_pow two_ne_zero,zero_add]

end ExteriorPhase

end Curvature.Optical.Lapse.FixedExterior
