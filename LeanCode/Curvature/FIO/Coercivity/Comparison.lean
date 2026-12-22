import Curvature.FIO.Coercivity.Model

/-!
# The scalar comparison as a two-row bijection

Lemma 26.11 (`st:fd028-2:coercivity`). The unweighted comparison
uses the two scalar bijections with sum and difference signs. The
parallelogram identity gives the square-sum constants without any
orthogonality assumption on the two images.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ComplexConjugate
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Band Dstar)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


open Weights (pair pair_zero pair_one pair_surj pair_sq)

def pairMap {B : Type*} [AddCommGroup B] [Module ℂ B] (f g : B →ₗ[ℂ] Scalar) : B →ₗ[ℂ] H where
  toFun x := pair (f x) (g x)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact map_add f x y
    · exact map_add g x y
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact map_smul f c x
    · exact map_smul g c x

namespace Model
variable {τ : ℝ} (a b : Model τ)

def sumDifference : H →ₗ[ℂ] H :=
  let f := a.F.toLinearMap.comp (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => Scalar) 0).toLinearMap
  let g := b.F.toLinearMap.comp (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => Scalar) 1).toLinearMap
  pairMap (f + g) (f - g)

theorem sumDifference_apply (x : H) :
    a.sumDifference b x = pair (a.F (x 0) + b.F (x 1)) (a.F (x 0) - b.F (x 1)) := rfl

theorem sumDifference_sq (x : H) :
    3/2 * ‖x‖^2 ≤ ‖a.sumDifference b x‖^2 ∧ ‖a.sumDifference b x‖^2 ≤ 5/2 * ‖x‖^2 := by
  rw [sumDifference_apply,pair_sq,pair_norm x,parallelogram_law_with_norm ℂ]
  obtain ⟨hl,hu⟩ := a.comparison (x 0)
  obtain ⟨hl',hu'⟩ := b.comparison (x 1)
  constructor <;> linarith

theorem sumDifference_upper (x : H) : ‖a.sumDifference b x‖ ≤ 2 * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [(a.sumDifference_sq b x).2,sq_nonneg ‖x‖]

def J : H →L[ℂ] H := (a.sumDifference b).mkContinuous 2 (a.sumDifference_upper b)

theorem J_apply (x : H) :
    a.J b x = pair (a.F (x 0) + b.F (x 1)) (a.F (x 0) - b.F (x 1)) := rfl

theorem J_lower (x : H) : ‖x‖ ≤ ‖a.J b x‖ := by
  change ‖x‖ ≤ ‖a.sumDifference b x‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [(a.sumDifference_sq b x).1,sq_nonneg ‖x‖]

theorem J_upper (x : H) : ‖a.J b x‖ ≤ 2 * ‖x‖ := a.sumDifference_upper b x

theorem J_bijective : Function.Bijective (a.J b) := by
  constructor
  · intro x y he
    have hh := a.J_lower b (x-y)
    rw [map_sub,he,sub_self,norm_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  intro y
  obtain ⟨u,hu⟩ := a.bijective.2 ((2:ℝ)⁻¹ • (y 0 + y 1))
  obtain ⟨v,hv⟩ := b.bijective.2 ((2:ℝ)⁻¹ • (y 0 - y 1))
  refine ⟨pair u v,?_⟩
  rw [J_apply,pair_zero,pair_one,hu,hv,← pair_surj y]
  simp only [pair_zero,pair_one]
  congr 1 <;> module

end Model
end Curvature.FIO.Coercivity
