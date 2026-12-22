import Curvature.Optical.ParallelFrame.Covariant.Bound
import Curvature.Optical.Hodge.Codazzi

/-!
# Covariant derivatives of the parallel frame

Lemma 72.9 (`st:fd096-1:frame-covariant`). Apply the geometric
rotation identity to the prescribed broad-face pair, then use
the maximal estimate for its two torsion one-forms. No sign of
the determinant in the transported coordinates is assumed.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X xt)
open ParallelFrame (covariantCost covariantCost_pos)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M)

theorem rotation_law : H.RotationLaw := by
  intro t ht y w
  exact H.geometry.rotation_derivative (e := H.frame) H.frame_smooth
    (fun r hr q => H.frame_ortho (z := (r,q)) (ClosedData.mem hr))
    H.evolution.derivative ht y w

theorem covariant :
    (xt s 2 ⊤ H.frameDerivative + xt s 4 ⊤ H.frameDerivative) +
      (xt s 2 ⊤ (H.length H.rotationForm) + xt s 4 ⊤ (H.length H.rotationForm)) ≤
      ENNReal.ofReal ((4 * covariantCost K₀ Λ) * η) :=
  H.covariant_bound H.rotation_law

theorem frame_covariant (hK : 1 ≤ K₀) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s η h : ℝ} (H : BroadFace s η h K₀ Λ E M),
      (xt s 2 ⊤ H.frameDerivative + xt s 4 ⊤ H.frameDerivative) +
        (xt s 2 ⊤ (H.length H.rotationForm) + xt s 4 ⊤ (H.length H.rotationForm)) ≤
        ENNReal.ofReal (C * η) :=
  ⟨4 * covariantCost K₀ Λ,mul_pos (by norm_num) (covariantCost_pos hK hΛ),fun H => H.covariant⟩

end Curvature.Optical.BroadFace
