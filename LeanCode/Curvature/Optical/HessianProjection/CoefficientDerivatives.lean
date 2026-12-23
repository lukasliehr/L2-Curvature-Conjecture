import Curvature.Optical.HessianProjection.CoefficientFields

/-!
# The derivatives of the coefficients along U

Lemma `st:PIV-B2:coefficients`. On `Ω₀` the quotient rule with `U(q) = σ` gives `UF` in terms of
`Uτ, UZ, Uz, UK`. Further `Uτ = hNτ-sVτ`, and the slice derivative of the zero extensions of `χ'`
and `Ξ'` gives `UZ = (∇'_Uχ')(U,U)+2χ'(A_U,U)` and `Uz = (∇'_UΞ')(U)+Ξ'(A_U)`. The field `U` is
tangent to the level `P'`, so `UK = d_{P'}K(U)`.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open ClosedData (coords)
open Slab (side coord)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {p : ℝ × M} {θ θ' : A} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (hθ' : θ' ∈ O)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- `Uf = hNf-sVf`, from `U = hN-sV`. -/
theorem diff_U (f : ℝ × M → ℝ) : diff J f p ((0:ℝ),U P p θ θ') =
    sinSq P p θ θ' * diff J f p ((0:ℝ),PhaseSlab.normal P p θ) -
      s P p θ θ' * diff J f p ((0:ℝ),V P p θ θ') := by
  have h : ((0:ℝ),U P p θ θ') = sinSq P p θ θ' • ((0:ℝ),PhaseSlab.normal P p θ) -
      s P p θ θ' • ((0:ℝ),V P p θ θ') := by
    rw [(angle_vectors P).1]
    ext
    · simp
    · rfl
  rw [h,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

include hp hθ hθ'

/-- `UZ = (∇'_Uχ')(U,U)+2χ'(A_U,U)`. -/
theorem Z_derivative : diff J (fun q => Z P q θ θ') p ((0:ℝ),U P p θ θ') =
    sliceD D p (fun q => two (chi P q θ')) (U P p θ θ') (fun _ => U P p θ θ') +
      2 * chi P p θ' (acceleration P p θ θ') (U P p θ θ') := by
  have h := sliceD_rule (D := D) (smooth_chi P hθ') (Y := fun _ q => U P q θ θ')
    (fun _ => smooth_U P hθ hθ') hp (U P p θ θ')
  refine h.trans (congrArg _ ?_)
  let W : E := covE D p (fun q => U P q θ θ') ((0:ℝ),U P p θ θ')
  have h₁ : chi P p θ' W (U P p θ θ') = chi P p θ' (acceleration P p θ θ') (U P p θ θ') := by
    have h₂ := (extended P hp hθ' W (U P p θ θ')).1
    rw [(angle_projections P hp hθ hθ').2.2.1] at h₂
    exact h₂.symm
  have h₃ : chi P p θ' (U P p θ θ') W = chi P p θ' W (U P p θ θ') :=
    (forms_symm P hp hθ' _ _).2.1
  rw [Fin.sum_univ_two]
  change chi P p θ' W (U P p θ θ') + chi P p θ' (U P p θ θ') W = _
  rw [h₃,h₁]
  ring

/-- `Uz = (∇'_UΞ')(U)+Ξ'(A_U)`. -/
theorem z_derivative : diff J (fun q => z P q θ θ') p ((0:ℝ),U P p θ θ') =
    sliceD D p (fun q => one (Xi P q θ')) (U P p θ θ') (fun _ => U P p θ θ') +
      Xi P p θ' (acceleration P p θ θ') := by
  have h := sliceD_rule (D := D) (smooth_Xi P hθ') (Y := fun _ q => U P q θ θ')
    (fun _ => smooth_U P hθ hθ') hp (U P p θ θ')
  refine h.trans (congrArg _ ?_)
  rw [Fin.sum_univ_one]
  exact ((extended P hp hθ' (covE D p (fun q => U P q θ θ') ((0:ℝ),U P p θ θ')) 0).2.2.2).symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- `UK = d_{P'}K(U)`. -/
theorem K_derivative : diff J (fun q => K P q θ') p ((0:ℝ),U P p θ θ') =
    screenD P p θ' (fun q => K P q θ') (U P p θ θ') := by
  change _ = diff J (fun q => K P q θ') p ((0:ℝ),projN P p θ' (U P p θ θ'))
  rw [(angle_projections P hp hθ hθ').2.2.1]

/-- The quotient rule for `F = τ/q-Z/q²+2z/q+K` where `q ≠ 0`. -/
theorem F_derivative (h₀ : q P p θ θ' ≠ 0) (X : ℝ × E) :
    diff J (fun r => F P r θ θ') p X = diff J (fun r => tau P r θ) p X / q P p θ θ' -
      tau P p θ * diff J (fun r => s P r θ θ') p X / q P p θ θ' ^ 2 -
        diff J (fun r => Z P r θ θ') p X / q P p θ θ' ^ 2 +
          2 * Z P p θ θ' * diff J (fun r => s P r θ θ') p X / q P p θ θ' ^ 3 +
            2 * diff J (fun r => z P r θ θ') p X / q P p θ θ' -
              2 * z P p θ θ' * diff J (fun r => s P r θ θ') p X / q P p θ θ' ^ 2 +
                diff J (fun r => K P r θ') p X := by
  have hs : p ∈ space J M := ⟨hp,mem_univ _⟩
  have hd {f : ℝ × M → ℝ} (hf : SmoothFunction J E f) :=
    (regular_of_smooth hf 1 (space J M)).hasDiff relOpen_space hs le_rfl
  have hτ := hd (smooth_tau P hθ)
  have hZ := hd (smooth_Z P hθ hθ')
  have hz := hd (smooth_z P hθ hθ')
  have hK := hd (smooth_K P hθ')
  have hq := (hd (smooth_s P hθ hθ')).sub_const 1
  have hx : p.2 ∈ (preferred (E := E) p).source := preferred_source p
  have e₀ : coord (preferred (E := E) p) (fun r => s P r θ θ') (coords (preferred p) p) - 1 =
      q P p θ θ' := congrArg (· - 1) (coord_apply hx _)
  have hr : HasFDerivWithinAt
      (fun y => (coord (preferred (E := E) p) (fun r => s P r θ θ') y - 1)⁻¹)
      (-(q P p θ θ' ^ 2)⁻¹ • diff J (fun r => s P r θ θ') p) (side J.carrier E)
      (coords (preferred p) p) :=
    ((hasDerivAt_inv h₀).congr_deriv rfl).comp_hasFDerivWithinAt_of_eq _ hq e₀.symm
  have hF := (((hτ.mul hr).sub (hZ.mul (hr.mul hr))).add ((hz.mul hr).const_mul 2)).add hK
  have hv := diff_of_has (f := fun r => tau P r θ * (q P r θ θ')⁻¹ -
    Z P r θ θ' * ((q P r θ θ')⁻¹ * (q P r θ θ')⁻¹) + 2 * (z P r θ θ' * (q P r θ θ')⁻¹) +
      K P r θ') hp hF
  have he : (fun r => F P r θ θ') = fun r => tau P r θ * (q P r θ θ')⁻¹ -
    Z P r θ θ' * ((q P r θ θ')⁻¹ * (q P r θ θ')⁻¹) + 2 * (z P r θ θ' * (q P r θ θ')⁻¹) +
      K P r θ' := funext fun r => by
    rw [F,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,sq,mul_inv]
    ring
  have e₁ : coord (preferred (E := E) p) (fun r => tau P r θ) (coords (preferred p) p) =
      tau P p θ := coord_apply hx _
  have e₂ : coord (preferred (E := E) p) (fun r => Z P r θ θ') (coords (preferred p) p) =
      Z P p θ θ' := coord_apply hx _
  have e₃ : coord (preferred (E := E) p) (fun r => z P r θ θ') (coords (preferred p) p) =
      z P p θ θ' := coord_apply hx _
  rw [he,hv]
  clear hF hv he hd hτ hZ hz hK hq hr
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul,Pi.mul_apply,e₀,e₁,e₂,e₃]
  field_simp
  ring

/-- **Lemma** `st:PIV-B2:coefficients`. On `Ω₀` the derivatives of the coefficients along `U`. -/
theorem coefficient_derivatives (h₀ : p ∈ domain P θ θ') :
    diff J (fun r => F P r θ θ') p ((0:ℝ),U P p θ θ') =
      diff J (fun r => tau P r θ) p ((0:ℝ),U P p θ θ') / q P p θ θ' -
        tau P p θ * sigma P p θ θ' / q P p θ θ' ^ 2 -
          diff J (fun r => Z P r θ θ') p ((0:ℝ),U P p θ θ') / q P p θ θ' ^ 2 +
            2 * Z P p θ θ' * sigma P p θ θ' / q P p θ θ' ^ 3 +
              2 * diff J (fun r => z P r θ θ') p ((0:ℝ),U P p θ θ') / q P p θ θ' -
                2 * z P p θ θ' * sigma P p θ θ' / q P p θ θ' ^ 2 +
                  diff J (fun r => K P r θ') p ((0:ℝ),U P p θ θ') ∧
    diff J (fun r => tau P r θ) p ((0:ℝ),U P p θ θ') =
      sinSq P p θ θ' * diff J (fun r => tau P r θ) p ((0:ℝ),PhaseSlab.normal P p θ) -
        s P p θ θ' * diff J (fun r => tau P r θ) p ((0:ℝ),V P p θ θ') ∧
    diff J (fun r => Z P r θ θ') p ((0:ℝ),U P p θ θ') =
      sliceD D p (fun r => two (chi P r θ')) (U P p θ θ') (fun _ => U P p θ θ') +
        2 * chi P p θ' (acceleration P p θ θ') (U P p θ θ') ∧
    diff J (fun r => z P r θ θ') p ((0:ℝ),U P p θ θ') =
      sliceD D p (fun r => one (Xi P r θ')) (U P p θ θ') (fun _ => U P p θ θ') +
        Xi P p θ' (acceleration P p θ θ') ∧
    diff J (fun r => K P r θ') p ((0:ℝ),U P p θ θ') =
      screenD P p θ' (fun r => K P r θ') (U P p θ θ') :=
  ⟨F_derivative P hp hθ hθ' (domain_range P h₀.2).2.2 _,diff_U P _,Z_derivative P hp hθ hθ',
    z_derivative P hp hθ hθ',K_derivative P hp hθ hθ'⟩

end Curvature.Optical.Canonical
