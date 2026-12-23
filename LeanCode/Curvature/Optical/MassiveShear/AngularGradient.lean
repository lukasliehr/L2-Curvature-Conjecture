import Curvature.Optical.MassiveShear.AngularGradient.Assembly
import Curvature.Optical.MassiveShear.AngularGradient.EnvelopeBound
import Curvature.Optical.MassiveShear.AngularGradient.ResidualDomain

/-!
# The angular gradient of the residual

`st:fd116-2:angular-gradient`. For every split the residual `Y` and its derivative `D_ωY` in a unit
direction are bounded by `Cη` in `L²(H) ∩ L⁶(H)` on every face. The constant is chosen after `K`,
the thresholds and the profiles, before the preparation, the split, the face and the direction.

On a cut the source of the block equation is bounded by `Cη` in `H^{-1/2}`, so the solution is
bounded by `Cη` in `H^{1/2}`. The square of its `L²` norm and the sixth power of its `L⁶` norm are
at most multiples of the square of the `L²` norm of the source, with factors of order `1` and `η⁴`.
The integral in time of this square is at most `Cη²`.
-/

open Set
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space planeAt)
open Sharp (X)

/-- `st:fd116-2:angular-gradient`. The norms are those of `L²(H,dt dA)` and `L⁶(H,dt dA)`. The
sizes are continuous on the closed face, so the norms are those of measurable functions. -/
theorem angular_gradient {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) : ∃ C : ℝ, 0 < C ∧
    ∀ {S h η : ℝ} (D : Prepared K T prof S h η)
      {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
      {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}, D.Split U Z →
        ∀ (v : ℝ) (θ : Sphere) (ϑ : planeAt θ), ‖ϑ‖ = 1 →
          ∀ G ∈ ({fun p => D.residual U p θ,D.residualD U ϑ} :
              Set (ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ)),
            ContinuousOn (D.mag θ G ∘ (D.face v θ).Φ) (ClosedData.cylinder 0 S X) ∧
              (D.face v θ).bulk 2 (D.mag θ G) + (D.face v θ).bulk 6 (D.mag θ G) ≤
                ENNReal.ofReal (C*η) := by
  obtain ⟨E,hE,he⟩ := envelope_slab K
  refine ⟨gradientCost T prof E,gradientCost_pos T prof E,
    fun {S h η} D {U Z} H v θ ϑ hϑ G hG => ?_⟩
  have hη := D.size.1
  obtain ⟨h₁,h₂⟩ := H.residual_continuousOn v θ ϑ
  obtain ⟨k₁,k₂⟩ := H.gradient_norms v θ hϑ hE (he (D.face v θ) (D.bounds v θ) ϑ hϑ)
    fun t => H.residualPair_domain v θ t
  rcases hG with rfl | rfl
  · exact ⟨h₁,k₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (faceCost_pos T _ _ E).le) hη))⟩
  · exact ⟨h₂,k₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (faceCost_pos T _ _ E).le) hη))⟩

end Curvature.Optical.MassiveShear
