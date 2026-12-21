import Curvature.Weighted.Elliptic.Forward.End.Radius
import Curvature.Weighted.Elliptic.Forward.End.Bounds
import Curvature.Weighted.Elliptic.Forward.Linear

/-!
# A uniform Laplacian bound on a supported end piece

Step 6 of Theorem 16.25 (`sc:weighted-elliptic:scalar-critical`).
The support is closed in all of Euclidean space and avoids a fixed
inner collar. Thus all weak jets used in the operator vanish almost
everywhere on that collar and the smaller open exterior suffices.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.Buffered (symbols)
open AtlasData (insideCost insideCost_finite)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace CoreAtlas
variable (A : CoreAtlas M)

def endLaplaceCost (Λ : ℝ) (Q : ℝ≥0∞) (i : Fin A.ne) :=
  ENNReal.ofReal (√3 * Λ) * (ENNReal.ofReal (√2) +
    insideCost A.R₀ (A.innerRadius i) * ENNReal.ofReal Λ * Q * Ordered.sixCost)

theorem endLaplaceCost_finite (Λ : ℝ) {Q : ℝ≥0∞} (hQ : Q < ⊤) (i : Fin A.ne) :
    A.endLaplaceCost Λ Q i < ⊤ := by
  obtain ⟨hl,hu⟩ := A.innerRadius_mem i
  have hh := insideCost_finite A.radius hl hu
  have hs := Ordered.sixCost_finite
  unfold endLaplaceCost
  finiteness

end CoreAtlas

namespace AtlasData
variable (A : AtlasData hg) (i : Fin A.ne)

theorem end_laplace_eq {z : X → ℝ} (hz : MemWeighted ⊤ 2 (-1/2) z)
    (hs : ∀ x ∉ A.ends i '' tsupport (A.ζ (.inl i)), z x = 0) :
    let f := fun x => weight x * Geometric.laplace ⊤ (metricMatrix (A.ends i) g) z x
    eLpNorm f 2 (vol (exterior A.R₀)) = eLpNorm f 2 (vol (exterior (A.innerRadius i))) := by
  let F := A.ends i '' tsupport (A.ζ (.inl i))
  have hc : IsClosed F := A.closed_image (.inl i)
  let U : Region := ⟨Fᶜ,hc.isOpen_compl⟩
  have hv : z =ᵐ[vol U] 0 := (ae_restrict_mem U.isOpen.measurableSet).mono fun x hx => hs x hx
  have hh := (ae_restrict_iff' U.isOpen.measurableSet).mp
    (Geometric.laplace_vanish (metricMatrix (A.ends i) g) hz.1 (le_top : U ≤ ⊤) hv)
  dsimp only
  rw [vol,vol,← eLpNorm_indicator_eq_eLpNorm_restrict (exterior _).isOpen.measurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (exterior _).isOpen.measurableSet]
  apply eLpNorm_congr_ae
  filter_upwards [hh] with x hx
  by_cases hm : x ∈ F
  · have hx₀ : x ∈ (exterior A.R₀ : Set X) := (A.end_mem i).mp (A.image_target (.inl i) hm)
    have hx₁ : x ∈ (exterior (A.innerRadius i) : Set X) := A.innerRadius_support i hm
    rw [indicator_of_mem hx₀,indicator_of_mem hx₁]
  · have he := hx hm
    simp [indicator,he]

theorem laplace_end {z : X → ℝ} (hz : MemWeighted ⊤ 2 (-1/2) z)
    (hs : ∀ x ∉ A.ends i '' tsupport (A.ζ (.inl i)), z x = 0) :
    eLpNorm (fun x => weight x * Geometric.laplace ⊤ (metricMatrix (A.ends i) g) z x)
      2 (vol (exterior A.R₀)) ≤ A.endLaplaceCost A.Λ A.Qg i * weightedNorm ⊤ 2 (-1/2) z := by
  obtain ⟨hl,hu⟩ := A.innerRadius_mem i
  have ht : (exterior (A.innerRadius i) : Set X) ⊆ (A.chart (.inl i)).target :=
    fun x hx => (A.end_mem i).mpr (hl.trans hx)
  rw [A.end_laplace_eq i hz hs]
  refine (A.laplace_chart (.inl i) ht hz).trans ?_
  unfold CoreAtlas.endLaplaceCost
  rw [mul_assoc (ENNReal.ofReal (√3*A.Λ)),add_mul,mul_assoc _ Ordered.sixCost]
  exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left (A.end_inside i hl hu) _)) _

end AtlasData
end Curvature.Weighted.Elliptic
