import Curvature.Exterior.Buffered
import Curvature.Exterior.Trajectory.Basic

/-!
# Comparison charts on a dyadic tail

For `st:a16-exterior:coefficients`, the radius, graph bound, model
width and the sequence controlling the model metric are common to all
centres on the tail. No choice of maps continuous in the centre is
needed for the estimates.
-/

open Filter Metric Set
open scoped ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Coefficients

def Charts (p : Parameters) (η : ℝ) (f : Fields) (j₀ : ℕ) (τ M H : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ j ≥ j₀, ∀ c ∈ buffer (radius j) 0,
    ∃ (d : Comparison p η f j c τ M C) (Y : Trajectory.Field), Buffered d H Y

structure Bounds (f : Fields) (η : ℝ) (j m : ℕ) (U : Set Einstein.SpatialVector)
    (C : ℝ) : Prop where
  forms : ∀ t ∈ Icc 0 f.S, scaledNorm (radius j) U m (f.spatial t - 1) +
    ENNReal.ofReal (radius j) * scaledNorm (radius j) U m (f.k t) ≤
      ENNReal.ofReal (C * f.enlarged η j)
  lapse : ∀ t ∈ Icc 0 f.S, scaledNorm (radius j) U m (1 - f.lapse t) ≤
    ENNReal.ofReal (C * (η^2 / radius j))

end Curvature.Exterior.Coefficients
