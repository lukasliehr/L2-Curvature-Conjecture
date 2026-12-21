import Curvature.Weighted.Elliptic.UniformCentral.Constants
import Curvature.Weighted.Elliptic.Critical

/-!
# Uniform central scalar inverses

Lemma 16.38 (`st:fd016-2:central`). The cost, exterior radius,
Sobolev constant and all buffer parameters are fixed by the data and
the real potential budget. The inverse on the weighted spaces is the
one already identified with the unique energy solution.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.JacobiData

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    (D : JacobiData M) {P : ℝ}

variable [MeasurableSpace M] [BorelSpace M]

namespace Member

variable {g k : BilinearField I M} {hg : IsRiemannian I g}
    {D} (h : D.Member hg k) {Z : M → ℝ}

include h in
theorem sobolev_inequality : Hilbert.ManifoldEnergy.SobolevBound hg D.sobolevBound :=
  ⟨zero_le_one.trans D.sobolevBound_one,fun t =>
    (h.atlas.sobolev.2 t).trans (mul_le_mul_of_nonneg_right h.sobolev ENNReal.toReal_nonneg)⟩

theorem central_bound (hP : 1 ≤ P) (hV : h.atlas.Potential Z)
    (hZ : ∀ p, Z p ≤ D.Λ^2 * D.K₀^2)
    (hB : eLpNorm (fun p => D.core.w p * Z p) 2 h.atlas.μ ≤ ENNReal.ofReal P)
    (y : h.atlas.Space 0 (-5/2)) :
    ‖h.atlas.inverse hV y‖ ≤ D.centralCost P * h.atlas.sourceSize (h.atlas.repr y) := by
  refine (h.atlas.inverse_bound hV (D.outerRadius_ge P) (h.small_error hP hB)
    (h.controls P hV hZ) y).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (h.atlas.sourceSize_nonneg _)

end Member

theorem central (hP : 1 ≤ P) :
    ∃ C S : ℝ, 1 ≤ C ∧ 1 ≤ S ∧ ∀ {g : BilinearField I M} {hg : IsRiemannian I g}
      {k : BilinearField I M} (h : D.Member hg k) {Z : M → ℝ},
      ContMDiff I 𝓘(ℝ,ℝ) ∞ Z → (∀ p, 0 ≤ Z p ∧ Z p ≤ D.Λ^2 * D.K₀^2) →
      eLpNorm (fun p => D.core.w p * Z p) 2 h.atlas.μ ≤ ENNReal.ofReal P →
      ∃ hV : h.atlas.Potential Z, Function.Bijective (h.atlas.J hV) ∧ h.atlas.Sg ≤ S ∧
        ∀ y : h.atlas.Space 0 (-5/2),
          h.atlas.J hV (h.atlas.inverse hV y) = y ∧
          h.atlas.EnergySolution Z (h.atlas.repr y)
            (h.atlas.energyInverse hV (h.atlas.source_repr y)) ∧
          h.atlas.repr (h.atlas.inverse hV y) =ᵐ[h.atlas.μ]
            ⇑(h.atlas.energyInverse hV (h.atlas.source_repr y)).value ∧
          ‖h.atlas.inverse hV y‖ ≤ C * h.atlas.sourceSize (h.atlas.repr y) := by
  refine ⟨D.centralCost P,D.sobolevBound,D.centralCost_one _,D.sobolevBound_one,?_⟩
  intro g hg k h Z hs hZ hB
  have hV := h.make_potential hs (fun p => (hZ p).1) hB
  exact ⟨hV,h.atlas.J_bijective hV,h.sobolev,fun y =>
    ⟨h.atlas.J_inverse hV y,h.atlas.energyInverse_spec hV (h.atlas.source_repr y),
      h.atlas.inverse_value hV y,h.central_bound hP hV (fun p => (hZ p).2) hB y⟩⟩

end Curvature.Weighted.Elliptic.JacobiData
