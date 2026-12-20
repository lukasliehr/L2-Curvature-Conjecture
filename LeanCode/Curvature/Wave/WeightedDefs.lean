import Curvature.Wave.System.Basic

/-!
# Weighted energy on a cone

Common expressions for Proposition 18.8 (`sc:wave:finite-propagation`).
The cutoff and its derivative factor are supplied separately. On the actual
prefix both vanish outside the open spatial ball, so no regularity of the
chosen representatives off the system domain is used.
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.System

variable {d q : ℕ} (S : System d q)

def weightedEnergy (U : Point d → Eucl q) (w : Point d → ℝ) (t : ℝ) : ℝ :=
  ∫ x, w (t, x) * S.energy U (t, x)

def weightedSource (T R v : ℝ) (x₀ : Eucl d) (U F : Point d → Eucl q)
    (w g : Point d → ℝ) (p : Point d) : ℝ :=
  w p * (⟪U p, F p⟫ + ⟪U p, S.correction T p (U p)⟫) -
    g p * (v * (R - v * p.1) * S.energy U p +
      ∑ j, (p.2 - x₀) j * S.flux U j p)

def weightedRate (T R v : ℝ) (x₀ : Eucl d) (U F : Point d → Eucl q)
    (w g : Point d → ℝ) (t : ℝ) : ℝ :=
  ∫ x, S.weightedSource T R v x₀ U F w g (t, x)

end Curvature.Wave.System
