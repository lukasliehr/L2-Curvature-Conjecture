import Curvature.Graph.Labels
import Curvature.Graph.Rectangle.Basic
import Curvature.Graph.ExactH.Basic

/-!
# A single linear representative for the graph height

For Lemma 28.23 (`st:fd030-3:smooth-map`), all labels use the
same chosen continuous representative of the section. Uniqueness
upgrades the a.e. linear laws to pointwise laws on the manifold.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap

open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

def rep (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (v : D.core.XSpace δ) : Y → ℝ :=
  (Labels.representative D hd d v).exists.choose

theorem rep_smooth (v : D.core.XSpace δ) : ContMDiff I 𝓘(ℝ,ℝ) 1 (rep D hd d v) :=
  (Labels.representative D hd d v).exists.choose_spec.1

theorem rep_ae (v : D.core.XSpace δ) :
    rep D hd d v =ᵐ[volumeMeasure hg] D.core.reprX v :=
  (Labels.representative D hd d v).exists.choose_spec.2

theorem rep_add (u v : D.core.XSpace δ) :
    rep D hd d (u+v) = rep D hd d u + rep D hd d v :=
  CoreAtlas.continuous_unique (rep_smooth D hd d _).continuous
    ((rep_smooth D hd d u).continuous.add (rep_smooth D hd d v).continuous)
    ((rep_ae D hd d _).trans ((D.core.reprX_add hg u v).trans
      (((rep_ae D hd d u).add (rep_ae D hd d v)).symm)))

theorem rep_smul (t : ℝ) (u : D.core.XSpace δ) :
    rep D hd d (t • u) = t • rep D hd d u :=
  CoreAtlas.continuous_unique (rep_smooth D hd d _).continuous
    (continuous_const.smul (rep_smooth D hd d u).continuous)
    ((rep_ae D hd d _).trans ((D.core.reprX_smul hg t u).trans
      ((rep_ae D hd d u).const_smul t).symm))

theorem rep_zero : rep D hd d 0 = 0 := by
  simpa only [zero_smul] using rep_smul D hd d 0 0

def repLinear (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) :
    D.core.XSpace δ →ₗ[ℝ] (Y → ℝ) where
  toFun := rep D hd d
  map_add' := rep_add D hd d
  map_smul' := rep_smul D hd d

theorem chart_local (i : Labels.Index S) (u : D.core.XSpace δ) :
    Weighted.LocalSobolev (Labels.working S i) 2 (Labels.read S i (rep D hd d u)) :=
  Labels.local_in_chart D.core hg u (rep_ae D hd d u) (Labels.label_atlas S i)
    (Labels.working_target S i)

theorem read_contDiff (i : Labels.Index S) (u : D.core.XSpace δ) :
    ContDiffOn ℝ 1 (Labels.read S i (rep D hd d u)) (Labels.label S i).target :=
  Labels.chart_smooth (rep_smooth D hd d u) (Labels.label_atlas S i)

theorem transferCost_le_constant (Λ : ℝ) :
    (Labels.transferCost S D Λ δ).toReal ≤ Labels.constant S D hd Λ := by
  refine ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans (Labels.one_le_constant S D hd Λ)) ?_
  exact le_add_self.trans (Labels.cost_le S D hd Λ)

include hc in
theorem transfer_bound (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    (rank : Labels.Index S ↪ ℕ) (u : Labels.Sources S δ) :
    ‖Labels.transferCLM S rank D he hr d hc δ u‖ ≤ Labels.constant S D hd Λ * ∑ i, ‖u i‖ :=
  (Labels.transferCLM_norm S rank D he hr d hc δ u).trans
    (mul_le_mul_of_nonneg_right (transferCost_le_constant S D hd Λ) (by positivity))

end Curvature.Graph.SmoothMap
