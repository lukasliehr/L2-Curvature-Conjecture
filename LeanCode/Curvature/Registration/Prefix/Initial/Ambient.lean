import Curvature.Registration.Prefix.Initial.Labels
import Curvature.Terminal.InitialJets

/-!
# The initial ambient curvature budget

Lemma 130.6 (`st:fd195-1:initial`). The intrinsic zeroth bound used
for the initial jet estimate is the number one. The resulting factor
depends just on the order and the original lower volume ratio.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.PhysicalPrefix
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {K v₀ T₀ η r : ℝ} {m j u v : ℕ} (P : PhysicalPrefix K v₀ T₀ η r m)
attribute [local instance] Temporal.Space.leaf_countable

def initialFactor (j : ℕ) (hv : 0 < v₀) :=
  max 1 (Terminal.InitialJets.constant j 1 hv)

theorem initialFactor_ge (j : ℕ) (hv : 0 < v₀) : 1 ≤ initialFactor j hv := le_max_left _ _

theorem initial_ambient (hj : 1 ≤ j) (hm : j ≤ m) :
    P.h j P.start ≤ initialFactor j P.positive * P.Q j := by
  have hh := Terminal.InitialJets.bound P.scaled_initial hj zero_le_one P.positive
    P.scaled_complete P.scaled_radius P.low_size (P.Qₑ_finite hm)
  rw [P.initial_hₑ] at hh
  have hx := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.Qₑ_finite hm).ne) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (Terminal.InitialJets.constant_pos hj zero_le_one P.positive).le] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (P.Q_nonneg j))

end Curvature.Registration.PhysicalPrefix
