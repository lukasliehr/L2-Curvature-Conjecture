import Curvature.Optical.Hodge.Codazzi.Continuity
import Curvature.Optical.SectionCurl.Commutator.Rotation

/-!
# Weighted Codazzi and the derivative of the rotation form

Lemma `st:hodge:codazzi`. The two differential contractions agree with
the torsion expression on every section, including the two time caps.
The rotation identity uses only parallel orthonormality. Neither the
orientation of the parameter chart nor that of the frame is prescribed.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {t : ℝ}

theorem K_symm (hz : z ∈ ClosedData.cylinder 0 s X) (v w : X) :
    bilinear (G.K z) v w = bilinear (G.K z) w v :=
  G.P.K_symm (G.on_face hz) v w

theorem codazzi (hz : z ∈ ClosedData.cylinder 0 s X) {e : Basis₂}
    (he : Observer.OrthoFrame (G.γ z).toBilinForm e) (v : X) :
    G.divergence G.K hz.1 z.2 e v - oneFormEquiv X (dP (G.tr G.K) z) v =
        G.divergence G.weighted hz.1 z.2 e v - 1/2 * oneFormEquiv X (dP G.traceK z) v ∧
    G.divergence G.weighted hz.1 z.2 e v - 1/2 * oneFormEquiv X (dP G.traceK z) v =
      oneFormEquiv X (G.torsionQ z) v := by
  refine ⟨G.weighted_divergence hz he v,?_⟩
  rw [← G.weighted_divergence hz he,← G.curlTrace_eq hz he,G.codazzi_all hz he]

theorem rotation_derivative {e : ℝ → X → Basis₂}
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (ClosedData.cylinder 0 s X))
    (ho : ∀ t ∈ Icc 0 s, ∀ y i j, G.γ (t,y) (e t y i) (e t y j) = if i = j then 1 else 0)
    (hd : ∀ t ∈ Icc 0 s, ∀ y i, HasDerivWithinAt (fun r => e r y i)
      (-(G.A (t,y) (e t y i))) (Icc 0 s) t)
    (ht : t ∈ Icc 0 s) (y w : X) :
    HasDerivWithinAt (fun r => G.P.rotation e (r,y) w)
      (G.γ (t,y) w (e t y 0) * oneFormEquiv X (G.torsionQ (t,y)) (e t y 1) -
       G.γ (t,y) w (e t y 1) * oneFormEquiv X (G.torsionQ (t,y)) (e t y 0)) (Icc 0 s) t := by
  have he : Observer.OrthoFrame (G.γ (t,y)).toBilinForm (e t y) := ho _ ht y
  have h (u : X) : G.P.Q e ht y u = oneFormEquiv X (G.torsionQ (t,y)) u :=
    G.codazzi_all (ClosedData.mem ht) he u
  rw [← h,← h]
  exact G.P.rotation_derivative hs ho hd ht y w

end Curvature.Optical.Hodge.Geometry
