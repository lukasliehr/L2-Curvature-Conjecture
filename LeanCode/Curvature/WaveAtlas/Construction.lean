import Curvature.WaveAtlas.Construction.Restriction
import Curvature.WaveAtlas.WaveChart
import Curvature.WaveAtlas.Collar

/-!
# Uniform smooth mixed wave collar on a fixed atlas

Part 19, Theorem 132.29 (`st:a15-collar:wave`). Choose the fixed
layout, cutoffs, selection and constants first. For every input,
`Output.collar` gives the W1–W4 collar, including the weighted end
test and the clock on the full product. In the same output we retain

* `W.packet` on the larger filled interval, with the original cutoffs
  and all real Fourier estimates,
* `W.product`, `W.diffeo`, `W.represents`, `W.extension`,
  `W.ball_image`, `W.end_image`, `W.ball_margin`, `W.end_margin`,
  `local_extends` and `end_extends` for the larger time and label domains,
* `local_metric`, `end_metric` and the assignment identities identifying
  the common translated end solution, and
* `bounds` and `high` for the maps and ordered jets.

In particular the bounds in the larger wave coordinates apply even
outside the image of the shorter chart. The same choice works on
an empty family.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Construction

open Harmonic (X)
local notation "S₃" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

/-- The single family is chosen before making any of the smaller charts. -/
def Plan.output (Z : Plan L Λ M) (P : Input L A Λ M B) : Output Z P :=
  let W := (family Z.c P).some
  ⟨W,fun α => WaveChart.make (p := Z.params) Z.D (W.product α)
    Z.c.twice_lt Z.c.T_speed rfl Z.c.C_lambda Z.c.C_second Z.c.C_comparison⟩

universe u

/-- All choices of geometry and all low bounds are independent of
the data index type, of the higher caps and of the members. -/
theorem mixed_wave_collar (L : Layout Y r R N) (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) :
    ∃ Z : Plan L Λ M,
      R ≤ Z.params.R ∧ Z.params.R+2 ≤ Z.params.R' ∧
      Z.params.a ∈ Ioc (0:ℝ) 1 ∧ 1 ≤ Z.params.Λ ∧ Z.params.Λ = Z.params.M ∧
      2 * Z.params.a < Z.c.aW ∧
      (∀ B B' : ℕ → ℝ, ∀ i ≥ 1, (∀ j, 3 ≤ j → j ≤ i+1 → B j = B' j) →
        Z.c.jet B i = Z.c.jet B' i) ∧
      ∀ (A : Type u) (B : ℕ → ℝ) (P : Input L A Λ M B),
        ∃ O : Output Z P, ∀ α, (O.collar α).L = Z.E ∧
          (O.collar α).selection.chosen = Z.choice.chosen ∧
          ∀ i ≥ 1, ∀ j : Z.params.Local, ∀ t ∈ Ioo (-Z.params.a) Z.params.a,
            ∀ y ∈ ball (0:X) (3*r/2),
              ‖JetBounds.entries i (Z.D.G O.W.Q α (some j)) (Einstein.point t y)‖ ≤ Z.c.jet B i := by
  let Z := Plan.fixed L hΛ hm
  have hw : 2*Z.params.a < Z.c.aW :=
    Z.c.twice_lt.trans (by linarith [Z.c.T_mem.1,Z.c.T_lt])
  exact ⟨Z,Z.band.le,Z.params.end_ge,Z.params.a_mem,Z.params.lambda_ge,rfl,hw,
    fun _ _ _ hi he => Z.c.jet_congr hi he,fun _ _ P =>
      ⟨Z.output P,fun α => ⟨rfl,rfl,fun _ hi j _ ht y _ => (Z.output P).high α j hi ht y⟩⟩⟩

end Curvature.WaveAtlas.Construction
