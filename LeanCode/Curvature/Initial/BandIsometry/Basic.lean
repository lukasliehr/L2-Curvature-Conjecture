import Curvature.Initial.ScalarFreeze.Cap
import Curvature.Initial.ScalarRows

/-!
# Constants in the scalar band estimate

Proposition `st:scalar-assembly:band-isometry-prop`. The two separated
pair tests use the same coefficient. The radius in the low-frequency
test depends on the fixed partitions and ratio alone.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Φ)
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {R₀ ε B Λ : ℝ} {a : Phase g u R₀}
    {Q : Parameters} {P : Partitions} {L : ℕ} {ν : Sphere} {f : D}
variable {D₁ A₁ L₁ C : ℝ}

def nearCost (P : Partitions) (L : ℕ) (Q : Parameters) (ε B D₁ : ℝ) :=
  freezeCost B (P.freezeRadius L) Q.Cq * (D₁+2) * ε + 10 * Q.Cκ * ε

def bandCost (P : Partitions) (L : ℕ) (Q : Parameters) (ε B D₁ A₁ L₁ : ℝ) :=
  P.neighborCount L * nearCost P L Q ε B D₁ + P.N * CK * A₁ + L₁

def bandRho (P : Partitions) (L : ℕ) (Q : Parameters) (ε B D₁ A₁ L₁ C : ℝ) :=
  max (bandCost P L Q ε B D₁ A₁ L₁) (3*C*(B*P.cutoff L)^((5:ℝ)/2)*ε)

theorem nearCost_nonneg (P : Partitions) (L : ℕ) (Q : Parameters)
    (hε : 0 ≤ ε) (hB : 2 ≤ B) (hD : 0 ≤ D₁) : 0 ≤ nearCost P L Q ε B D₁ := by
  have hf := freezeCost_nonneg hB (P.freezeRadius_one L) Q.q_nonneg
  have hk := Q.kappa_nonneg
  unfold nearCost
  positivity

theorem bandRho_nonneg (P : Partitions) (L : ℕ) (Q : Parameters)
    (hε : 0 ≤ ε) (hB : 2 ≤ B) (hC : 0 ≤ C) :
    0 ≤ bandRho P L Q ε B D₁ A₁ L₁ C := by
  refine le_trans ?_ (le_max_right _ _)
  have := zero_lt_one.trans_le (P.cutoff_ge_one L)
  have : 0 < B := by linarith
  positivity

theorem Partitions.outer_radius (P : Partitions) (L : ℕ) (hB : 2 ≤ B) :
    B ≤ B * P.cutoff L :=
  le_mul_of_one_le_right (by linarith) (P.cutoff_ge_one L)

end Curvature.Initial.ScalarAssembly
