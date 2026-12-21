import Curvature.Wave.ReductionCoefficients.Example
import Curvature.Wave.ReductionCoefficients.Uniform

/-!
# Coefficients of the wave reduction

Lemma 18.11 (`st:wave:coefficients`). `pointwise` gives parts (1)–(3).
Use `compact_coercivity` on a compact nonempty set and
`uniform_coercivity` for the quantitative hypotheses on an arbitrary
set. The smooth example `Example.not_uniform` has no such positive
lower bound on its entire domain.
-/

open Matrix
open scoped Matrix Real
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ}

theorem pointwise {G : Mat (d+1)} (hG : Lorentz G) (hS : Spacelike G) :
    0 < n G ∧ n G ^ 2 = shiftSq G - G 0 0 ∧
    G.det = -(n G ^ 2) * (spatial G).det ∧ ρ G = n G * √(spatial G).det ∧
    G⁻¹ 0 0 = -(n G ^ 2)⁻¹ ∧
    (∀ i : Fin d, G⁻¹ 0 i.succ = (n G ^ 2)⁻¹ * β G i) ∧
    (∀ i j : Fin d, G⁻¹ i.succ j.succ =
      (spatial G)⁻¹ i j - (n G ^ 2)⁻¹ * β G i * β G j) ∧
    (Timelike G ↔ √(shiftSq G) < n G) ∧
    a G = ρ G * (n G ^ 2)⁻¹ ∧ 0 < a G ∧
    (∀ ξ : Vec d, ρ G * (1 - (n G ^ 2)⁻¹ * shiftSq G) * (ξ ⬝ᵥ (spatial G)⁻¹ *ᵥ ξ) ≤
      ξ ⬝ᵥ c G *ᵥ ξ) ∧
    (Timelike G → (c G).PosDef) := by
  refine ⟨lapse_pos hG hS,lapse_sq hG hS,determinant hG hS,density hG hS,
    inverse_time hG hS,inverse_mixed hG hS,?_,timelike_iff hG hS,a_eq hG hS,
    a_pos hG hS,c_lower hG hS,c_pos hG hS⟩
  intro i j
  change spatial G⁻¹ i j = _
  rw [inverse_spatial hG hS,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,
    smul_eq_mul,mul_assoc]

end Curvature.Wave.CoordinateMetric
