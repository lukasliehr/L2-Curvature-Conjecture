import Curvature.Registration.TerminalStart.Extension
import Curvature.Registration.SmallGraph.PhysicalFace

/-!
# The boundary and the inward sign of the original reference

For st:fd034-2:terminal-start the relative comparison chart meets
the physical boundary of the reference precisely at clock zero.
The inward sign follows from the actual differential of the clock.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A₄" => 𝓘(ℝ,Model)

namespace CapReference
open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ) {q : M} {z : Target}

include R in
theorem terminal_nonpositive (hs : p.σ = -1) (q : M) : τ q ≤ 0 := by
  have ht : τ q ∈ J.carrier := R.onto ▸ mem_range_self q
  rw [R.interval,CapParameters.unit,hs,uIcc_of_ge (by norm_num : (-1:ℝ) ≤ 0)] at ht
  exact ht.2

theorem terminal_boundary (hs : p.σ = -1) (hq : q ∈ R.y.source)
    (hb : I.IsBoundaryPoint q) : τ q = 0 := by
  by_contra hn
  have ht := (R.terminal_nonpositive hs q).lt_of_ne hn
  have hz := R.y.map_source' hq
  have hu := R.terminal_interior hs hz (by rwa [R.time _ hq])
  have hd := (R.inverse_smooth.contMDiffAt
    (mem_interior_iff_mem_nhds.mp hu)).mdifferentiableAt (by simp)
  have he (v : TangentSpace I q) : mfderiv D₄ I R.y.invFun (R.y.toFun q)
      (mvfderiv I R.y.toFun q v) = v := by
    have H := R.inverse_coord hq v
    rwa [capParamD,mfderivWithin_eq_mfderiv (R.target_unique _ hz).uniqueMDiffWithinAt hd] at H
  have hi := hd.isInteriorPoint_of_surjective_mfderiv (fun v => ⟨_,he v⟩)
    BoundarylessManifold.isInteriorPoint
  rw [R.y.left_inv' hq] at hi
  exact (I.isBoundaryPoint_iff_not_isInteriorPoint q).mp hb hi

end CapReference

open Einstein.Cap (Half)
local notation "I" => (𝓡∂ 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Half M]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ)

include R in
theorem CapReference.terminal_inward (hs : p.σ = -1) {q a : M} (hq : τ q = 0)
    (ha : q ∈ (extChartAt I a).source) :
    0 < (-1:ℝ) * chartD I a q (normal I g τ q) 0 := by
  rw [neg_one_mul,neg_pos]
  by_contra! hle
  obtain ⟨f,D,A⟩ := R.clock q a ha
  let y := extChartAt I a q
  let H := {z : Target | 0 ≤ z 0}
  have hm : y ∈ (extChartAt I a).target := (extChartAt I a).map_source ha
  rw [extChartAt_target] at hm
  have ho := (chartAt Half a).open_target.preimage (I).continuous_symm
  have he : IsLocalMaxOn f H y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm.1),
      mem_nhdsWithin_of_mem_nhds (A.isOpen.mem_nhds A.mem)] with z hz hu hd
    have hh : z ∈ (extChartAt I a).target := by
      rw [extChartAt_target,range_modelWithCornersEuclideanHalfSpace]
      exact ⟨hu,hz⟩
    obtain ⟨w,hw,rfl⟩ := (extChartAt I a).surjOn hh
    change f (extChartAt I a w) ≤ f (extChartAt I a q)
    rw [A.agrees w hw hd,A.agrees _ ha A.mem,hq]
    exact R.terminal_nonpositive hs w
  have hv : chartD I a q (normal I g τ q) ∈ posTangentConeAt H y := by
    apply mem_posTangentConeAt_of_segment_subset
    have hy : 0 ≤ y 0 := (chartAt Half a q).property
    let L : Target →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact (convex_halfSpace_ge L.toLinearMap.isLinear 0).segment_subset hy (add_nonneg hy hle)
  have hd := (A.smooth.contDiffAt (A.isOpen.mem_nhds A.mem)).differentiableAt (by simp)
  have hl := he.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hv
  have ht : 0 < mvfderiv I τ q (normal I g τ q) := by
    have hh := R.flat_normal q (normal I g τ q)
    rw [normal_unit (R.timelike q),neg_mul,neg_inj] at hh
    exact (mul_pos_iff_of_pos_left (lapse_pos (R.timelike q))).mp (hh ▸ zero_lt_one)
  rw [A.deriv ha A.mem] at ht
  exact hl.not_gt ht

end Curvature.Registration
