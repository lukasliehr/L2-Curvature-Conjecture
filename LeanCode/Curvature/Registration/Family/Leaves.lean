import Curvature.Registration.Family.Leaves.Normal

/-!
# The upper and lower cap diffeomorphisms

Lemma 125.14 (st:fd188-2:caps), step 2. On the past graph retain
the entire ball of radius RU. At time zero use the outer ball
of radius R₂ and its inner subball. The volume charts use exactly
the two original leaf maps, with derivatives on the ambient strip.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
open ScalarRegion (column)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

open Temporal (inclusion)
open TopologicalSpace

namespace FamilyGeometry
variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)

variable {x : X}

theorem pastMap : G.CapMap W.a G.h G.pa (ball 0 F.RU) := by
  have hr := F.outer.trans F.margin
  exact ⟨isOpen_ball,G.height_smooth.mono (ball_subset_ball hr.le),
    fun _ hx => G.graph_mem ((mem_ball_zero_iff.mp hx).trans hr),
    fun y hy => (G.past y ((mem_ball_zero_iff.mp hy).trans hr)).symm⟩

theorem terminalMap {r : ℝ} (hr : r ≤ F.R₂) :
    G.CapMap W.b (fun _ => 0) G.pb (ball 0 r) :=
  ⟨isOpen_ball,contDiffOn_const,fun _ hx => G.cap_mem ((mem_ball_zero_iff.mp hx).trans_le hr),
    fun y hy => (G.terminal y ((mem_ball_zero_iff.mp hy).trans_le hr)).symm⟩

def chartA : MetricCoordinates S (W.Original W.a) := G.pastMap.parameter.chart
def chartB : MetricCoordinates S (W.Original W.b) := (G.terminalMap le_rfl).parameter.chart

theorem chartA_source : G.chartA.source = ball (0:X) F.RU := rfl
theorem chartB_source : G.chartB.source = ball (0:X) F.R₂ := rfl
theorem chartA_target : G.chartA.target = G.pa '' ball (0:X) F.RU := rfl
theorem chartB_target : G.chartB.target = G.outer := rfl
theorem chartA_map : G.chartA.toFun = G.pa := rfl
theorem chartB_map : G.chartB.toFun = G.pb := rfl

theorem chartA_smooth :
    ContMDiffOn S S ∞ G.chartA.toFun G.chartA.source ∧
      ContMDiffOn S S ∞ G.chartA.invFun G.chartA.target :=
  ⟨G.pastMap.parameter.smooth,G.pastMap.parameter.inverse_smooth⟩

theorem chartB_smooth :
    ContMDiffOn S S ∞ G.chartB.toFun G.chartB.source ∧
      ContMDiffOn S S ∞ G.chartB.invFun G.chartB.target :=
  ⟨(G.terminalMap le_rfl).parameter.smooth,(G.terminalMap le_rfl).parameter.inverse_smooth⟩

theorem form_a (hx : x ∈ ball (0:X) F.RU) (v w : X) :
    G.chartA.form ((W.r^2)⁻¹ • W.g₀ W.a) x v w =
      R.coordMetric (G.h x,x) (column (fderiv ℝ G.h x) v) (column (fderiv ℝ G.h x) w) :=
  G.pastMap.form hx v w

theorem form_b (hx : x ∈ ball (0:X) F.R₂) (v w : X) :
    G.chartB.form ((W.r^2)⁻¹ • W.g₀ W.b) x v w =
      R.coordMetric (0,x) (column 0 v) (column 0 w) := by
  have h := (G.terminalMap le_rfl).form hx v w
  rw [fderiv_fun_const] at h
  exact h

theorem normal_a (hx : x ∈ ball (0:X) F.RU) :
    G.physicalD (G.h x,x) (G.T₀ x) = W.r • Curvature.normal W.I W.g W.t (G.pa x).val := by
  have hv := ball_subset_ball F.outer.le hx
  exact G.pastMap.push_normal hx (G.unit x hv) (G.future x hv) (G.normal x hv)

theorem normal_b (hx : x ∈ ball (0:X) F.R₂) :
    G.physicalD (0,x) (R.coordT (0,x)) = W.r • Curvature.normal W.I W.g W.t (G.pb x).val := by
  have hx' := mem_ball_zero_iff.mp hx
  have h := G.physical_normal _ (G.cap_normal x hx')
  rw [show (G.Φ (0,x)).val = (G.pb x).val from (G.terminal x hx').symm] at h
  exact h

theorem inner_open : IsOpen G.inner :=
  (G.terminalMap (F.inner.trans F.R₁_lt).le).parameter.open_image
theorem outer_open : IsOpen G.outer := G.chartB.target_open
theorem U_open : IsOpen G.U := G.outer_open.preimage (W.transport W.a W.b).continuous
theorem chartA_sub : G.chartA.target ⊆ G.U := G.graphs.2.2.1
theorem inner_sub : G.inner ⊆ G.outer :=
  image_mono (ball_subset_ball (F.inner.trans F.R₁_lt).le)

theorem closed_graph_sub (hx : G.graph x ∈ G.Ω) : x ∈ ball (0:X) F.RU := by
  have hr := G.radius_bounds (u := G.h x) ⟨hx.1,hx.2.1.2⟩
  exact mem_ball_zero_iff.mpr ((hx.2.2.trans hr.2).trans_lt F.middle)

theorem closed_graph_image (hx : G.graph x ∈ G.Ω) : G.pa x ∈ G.U :=
  G.chartA_sub (G.chartA.map_source' (G.closed_graph_sub hx))

end FamilyGeometry
end Curvature.Registration
