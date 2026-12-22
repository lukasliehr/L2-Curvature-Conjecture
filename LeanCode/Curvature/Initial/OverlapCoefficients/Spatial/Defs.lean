import Curvature.Initial.OverlapCoefficients.Basic

/-!
# Consequences in the spatial remainder conventions

The explicit space-time word does not move the height and slope slots.
-/

open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Parabolic.Graph (Field)
open SpatialRemainders (Source matrixLength length direction Y)
open Sobolev (directional)

structure Spatial (g k : Field) (z : Source) (m : ℕ) (L η : ℝ) : Prop where
  elliptic : Parabolic.Interior.Elliptic (A g z)
  matrix : ∀ j ≤ m, matrixLength (A g) j z ≤ L
  source : ∀ j ≤ m, length direction (F g k) j z ≤ L
  pure : ∀ j ≤ m, 0 < j → length Y (F g k) j z ≤ L * η
  explicit : ∀ l : Parabolic.Interior.Mixed.Word, l.length ≤ m → 0 < l.length →
    |directional (l.map (fun i => direction (.inl i))) (F g k) z| ≤ L * η
  value : |F g k z| ≤ L * η + ‖z.2.2‖^2

end Curvature.Initial.OverlapCoefficients
