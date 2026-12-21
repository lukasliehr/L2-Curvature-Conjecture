import Curvature.Geometry.Temporal.Density
import Curvature.Geometry.NormalEvolution.Trace

/-!
# Differentiating the trace at an included end

Lemma 10.49. Extend each matrix entry by its tangent line on the
other side of the parameter set and use the inverse and trace rules at
the chosen point only. No geometric evolution away from the set enters.

See `st:fd010-1:normal-velocity`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)
open AlongMap (part)
open NormalEvolution (time space contract connection hessian laplacian normSq)


namespace Endpoints
open RicciCoordinates (Mat)

private theorem line_iff {f : ℝ → ℝ} {a s : ℝ} :
    HasLineDerivAt ℝ f a s 1 ↔ HasDerivAt f a s := by
  simp only [HasLineDerivAt,smul_eq_mul,mul_one]
  constructor
  · intro h
    have hu : HasDerivAt (fun r => f (s+r)) a (s-s) := by simpa using h
    simpa using hu.comp_sub_const s s
  · intro h
    exact HasDerivAt.comp_const_add s 0 (by simpa using h)

theorem trace_within {d : ℕ} {U : Set ℝ} {G K : ℝ → Mat d} {s n ρ : ℝ} {S E : Mat d}
    (hs : s ∈ U) (hG : (G s).PosDef) (hK : (K s).IsSymm)
    (hg : ∀ i j, HasDerivWithinAt (fun r => G r i j) (-2*n*K s i j) U s)
    (hk : ∀ i j, HasDerivWithinAt (fun r => K r i j)
      (-S i j + n * E i j - n * (K s * (G s)⁻¹ * K s) i j) U s)
    (he : contract (G s) E = ρ) :
    (∀ i j, HasDerivWithinAt (fun r => (G r)⁻¹ i j)
      (2*n*((G s)⁻¹ * K s * (G s)⁻¹) i j) U s) ∧
    HasDerivWithinAt (fun r => contract (G r) (K r))
      (-contract (G s) S + n * normSq (G s) (K s) + n * ρ) U s := by
  obtain ⟨B,hB,dB⟩ := extend_matrix (A := G) (C := fun i j => -2*n*K s i j) hs hg
  obtain ⟨L,hL,dL⟩ := extend_matrix (A := K) (C := fun i j =>
    -S i j + n * E i j - n * (K s * (G s)⁻¹ * K s) i j) hs hk
  have H := NormalEvolution.trace_evolution (G := B) (K := L) (n := n) (ρ := ρ)
    (S := S) (E := E) (x := s) (t := (1:ℝ))
    (by rwa [hB _ hs]) (by rwa [hL _ hs])
    (fun i j => line_iff.mpr (by rw [hL _ hs]; exact dB i j))
    (fun i j => line_iff.mpr (by rw [hL _ hs,hB _ hs]; exact dL i j)) (by rwa [hB _ hs])
  rw [hB _ hs,hL _ hs] at H
  refine ⟨fun i j => (line_iff.mp (H.1 i j)).hasDerivWithinAt.congr
    (fun r hr => by rw [hB _ hr]) (by rw [hB _ hs]),?_⟩
  exact (line_iff.mp H.2).hasDerivWithinAt.congr
    (fun r hr => by rw [hB _ hr,hL _ hr]) (by rw [hB _ hs,hL _ hs])

end Endpoints
end Curvature.Temporal
