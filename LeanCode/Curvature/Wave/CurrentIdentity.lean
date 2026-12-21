import Curvature.Wave.CurrentIdentity.Current

/-!
# Divergence of the scalar energy current

Lemma 18.14 (`st:wave:current-identity`). The identities in fact require
only one continuous derivative of the multiplier, and are independent of
its time orientation. The same divergence has the coordinate density form.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ} (M : CoordinateMetric d) {p : Point d}
    {X : Point d → Vec (d+1)} {φ : Point d → ℝ}

theorem current_identity (hp : p ∈ M.domain.carrier) (h : M.domain.HasOrder 2 φ)
    (hx : M.domain.HasOrder 1 X) :
    M.divergenceLower (M.Q φ) p = M.scalarBox φ p • M.differential φ p ∧
    M.divergence (M.current φ X) p =
      -(M.scalarBox φ p) * (M.differential φ p ⬝ᵥ X p) -
        1 / 2 * contraction (raiseBoth (M.g p) (M.Q φ p)) (M.deformation X p) ∧
    M.current φ X p = -(raiseBoth (M.g p) (M.Q φ p) *ᵥ lower (M.g p) (X p)) ∧
    M.divergence (M.current φ X) p = M.densityDivergence (M.current φ X) p :=
  ⟨M.divergence_stress hp h,M.divergence_current hp h hx,M.current_raised φ X hp,
    M.divergence_of_partials hp fun i => ⟨_,M.current_has hp h hx i⟩⟩

end Curvature.Wave.CoordinateMetric
