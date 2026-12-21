import Curvature.Graph.Heights.Extension.Weak
import Curvature.Graph.Heights.Translation.Weak

/-!
# Restriction data for the moving coordinates

The restriction of each chosen height has the three genuine L⁴
representatives on the same open ball. The Hessian on the working
domain is used before and after the change of coordinates.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Labels (Index label working read)
open SmoothMap (rep rep_ae rep_add repLinear)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N}
    {S : Selection p E} {i : Index S} (P : Ball S i)
    {δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) {h x : X}

set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

abbrev localValue (_P : Ball S i) (u : D.core.XSpace δ) := read S i (rep D hd d u)
abbrev localSlope (u : D.core.XSpace δ) := fderiv ℝ (P.localValue D hd d u)
abbrev localHess (u : D.core.XSpace δ) := Graph.second (working S i) (P.localValue D hd d u)

theorem local_input (u : D.core.XSpace δ) :
    MemLp (P.localValue D hd d u) 4 P.μ ∧ MemLp (P.localSlope D hd d u) 4 P.μ ∧
      MemLp (P.localHess D hd d u) 4 P.μ := by
  obtain ⟨C,hC,h⟩ := P.restriction D hd d
  have ht := (h u).trans_lt (ENNReal.mul_lt_top hC enorm_lt_top)
  obtain ⟨hp,_⟩ := ENNReal.add_lt_top.mp ht
  obtain ⟨hv,hs⟩ := ENNReal.add_lt_top.mp hp
  have hc := P.classical D hd d u
  exact ⟨⟨hc.continuousOn.aestronglyMeasurable P.O.isOpen.measurableSet,hv⟩,
    ⟨(hc.continuousOn_fderiv_of_isOpen P.O.isOpen le_rfl).aestronglyMeasurable
      P.O.isOpen.measurableSet,hs⟩,P.Hessian_mem D hd d u⟩

theorem rep_injective : Function.Injective (rep D hd d) := by
  intro u v he
  apply D.core.xSpace_ext (hg := hg)
  exact (rep_ae D hd d u).symm.trans (he.symm ▸ rep_ae D hd d v)

theorem rep_sub (u v : D.core.XSpace δ) :
    rep D hd d (u-v) = rep D hd d u - rep D hd d v :=
  map_sub (repLinear D hd d) u v

end Curvature.Graph.Heights.Ball
