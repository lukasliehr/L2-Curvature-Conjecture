import Curvature.Weighted.Elliptic.UniformLapse.Source
import Curvature.Weighted.Elliptic.Potential
import Curvature.Weighted.Elliptic.Lapse.Bounds

/-!
# An atlas-only exponent in the lapse barrier

Lemma 16.39 (`st:fd016-2:lapse`). The zero potential obeys the
same hypotheses of the uniform central estimate as the squared
second form. Evaluate its inverse at the latter source.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.JacobiData
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g k : BilinearField I M} {hg : IsRiemannian I g}
    (D : JacobiData M) {P : ℝ}

def barrierCost (P : ℝ) :=
  (D.core.centralCost D.Λ).toReal * (D.centralCost P * P)

def margin (P : ℝ) := Real.exp (-D.barrierCost P)

theorem margin_pos (P : ℝ) : 0 < D.margin P := Real.exp_pos _

theorem margin_le_one (hP : 1 ≤ P) : D.margin P ≤ 1 := by
  have hp := zero_lt_one.trans_le hP
  have hc := zero_lt_one.trans_le (D.centralCost_one P)
  rw [margin,Real.exp_le_one_iff,neg_nonpos,barrierCost]
  positivity

namespace Member
variable {D} (h : D.Member hg k)

theorem psi_upper (hP : 1 ≤ P)
    (hB : h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P) (p : M) :
    h.atlas.psi h.mixed.potential p ≤ D.barrierCost P := by
  have h₀ : ∀ p : M, (0 : M → ℝ) p ≤ D.Λ^2 * D.K₀^2 :=
    fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : eLpNorm (fun p => D.core.w p * (0 : M → ℝ) p) 2 h.atlas.μ ≤ ENNReal.ofReal P := by simp
  have hx := h.central_bound hP h.atlas.zero_potential h₀ he
    (h.atlas.sourceClass h.mixed.weighted)
  rw [h.atlas.sourceClass_size] at hx
  have hp : h.atlas.sourceSize (potential hg k) ≤ P :=
    ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans hP) (le_self_add.trans hB)
  exact (h.atlas.psi_bound h.mixed.potential p).trans
    (mul_le_mul_of_nonneg_left (hx.trans
      (mul_le_mul_of_nonneg_left hp (zero_le_one.trans (D.centralCost_one P)))) ENNReal.toReal_nonneg)

end Member
end Curvature.Weighted.Elliptic.JacobiData
