import Curvature.Graph.FirstJets.Pointwise
import Curvature.Weighted.ExteriorMetric.Pointwise

/-!
# Decay of the inverse time entry on a wave exterior

In `st:fd205-2:selected` the slice time may vary with the spatial
point. Use the same exterior norm bound at every time. The metric
difference is estimated in the Euclidean norm of all its entries
before applying the matrix operator norm estimate.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Real
noncomputable section

namespace Curvature.Restart
open Harmonic (X)
open Weighted (exterior weight)
open Einstein (point Sym eta)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "S₃" => 𝓘(ℝ,X)

namespace Selected

theorem inverse_entry {C : ℝ} {G : Sym 4} (hC : 1 ≤ C) (hG : G ∈ Einstein.canonicalSet C) :
    |G.val⁻¹ 0 0 + 1| ≤ C * ‖Einstein.entryMap 4 (G - eta)‖ := by
  have he : G.val⁻¹ - eta.val = G.val⁻¹ * (eta.val - G.val) * eta.val := by
    rw [mul_sub,sub_mul,mul_assoc,Einstein.eta_mul_self,
      Matrix.nonsing_inv_mul _ (G.val.isUnit_iff_isUnit_det.mp hG.1),mul_one,one_mul]
  have ht : eta.val 0 0 = -1 := by rw [← Einstein.eta_inv,Einstein.eta_time]
  have hh := Einstein.matrix_entry_le (G.val⁻¹ - eta.val) 0 0
  rw [Matrix.sub_apply,ht,sub_neg_eq_add,he] at hh
  refine hh.trans ((norm_mul_le _ _).trans ?_)
  rw [Einstein.eta_norm,mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_sub_rev]
  exact mul_le_mul hG.2.2.1 (Einstein.op_le_entryNorm (G-eta))
    (norm_nonneg _) (zero_le_one.trans hC)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A)

theorem deviation (s : Z.params.interval) {x : X} (hx : x ∈ exterior (2*Z.params.R')) :
    ‖(O.charts α).globalWave.deviation s.val x‖ ≤
      Weighted.ExteriorMetric.constant * Z.c.C / √(weight x) := by
  let χ := (O.charts α).globalWave
  let U := exterior (2*Z.params.R')
  have hs : ContDiffOn ℝ ∞ (χ.deviation s.val) U :=
    χ.deviation_smooth _ ((O.charts α).end_image s)
  have hu : Weighted.weightedNorm U 2 (-1/2) (χ.deviation s.val) ≤ ENNReal.ofReal Z.c.C :=
    O.end_size_bound α s
  have hm : Weighted.MemWeighted U 2 (-1/2) (χ.deviation s.val) :=
    ⟨Weighted.classical_localSobolev (hs.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),hu.trans_lt ENNReal.ofReal_lt_top⟩
  have he := Weighted.ExteriorMetric.pointwise (by linarith [Z.params.R_ge,Z.params.end_ge] :
    1 ≤ 2*Z.params.R') hs hm hx
  exact he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans Z.c.C_ge) hu)
    Weighted.ExteriorMetric.constant_pos.le) (Real.sqrt_nonneg _))

theorem time_entry (s : Z.params.interval) {x : X} (hx : x ∈ exterior (2*Z.params.R')) :
    |((O.charts α).globalWave.G (point s.val x)).val⁻¹ 0 0 + 1| ≤
      Weighted.ExteriorMetric.constant * Z.c.C ^ 2 / √(weight x) := by
  have he := inverse_entry Z.c.C_ge ((O.charts α).end_region s _ hx)
  exact he.trans ((mul_le_mul_of_nonneg_left (deviation O α s hx)
    (zero_le_one.trans Z.c.C_ge)).trans_eq (by ring))

end Selected
end Curvature.Restart
