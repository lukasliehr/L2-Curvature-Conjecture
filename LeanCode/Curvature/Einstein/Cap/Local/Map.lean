import Curvature.Einstein.Cap.Local.Cone
import Curvature.Einstein.Cap.Local.Chart

/-!
# Transporting the metric equality through the polynomial charts

The two normal-coordinate maps and the comparison chart are smooth in
the full model. The geometric metric identity is used only on the part
where the signed time is nonpositive.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cap

open Sobolev (axis)
open Registration (IsometryOn)
local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

namespace Local

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}
    {A : Face N M ε} {B : Face N P ε} {p : N}


omit [IsManifold R ∞ M] in
theorem target_nonnegative {z : M} {x : X} (hx : x ∈ (extChartAt R z).target) :
    0 ≤ x 0 := by
  obtain ⟨y,hy,rfl⟩ := (extChartAt R z).surjOn hx
  exact (chartAt Half z y).property

def coordinate (a : Normal A p) (b : Normal B p) (H : Registration.Gauge.Map) :=
  (a.Z.symm.trans H).trans b.Z

namespace Comparison

variable {a : Normal A p} {b : Normal B p} {H : Registration.Gauge.Map}
    (c : Comparison (a.Z.source ∩ b.Z.source) a.G b.G H)
include c

omit c in
theorem domain {x : X} (hx : x ∈ (coordinate a b H).source) :
    x ∈ a.Z.target ∧ a.Z.symm x ∈ H.source ∧ H (a.Z.symm x) ∈ b.Z.source :=
  ⟨hx.1.1,hx.1.2,hx.2⟩

theorem domain_of_mem {x : X} (hx : x ∈ a.Z.target) (hy : a.Z.symm x ∈ H.source) :
    x ∈ (coordinate a b H).source := ⟨⟨hx,hy⟩,(c.target (H.map_source hy)).2⟩

theorem forward : Transfer (A.j p) (B.j p) (coordinate a b H) := by
  constructor
  · have hs : ContDiffOn ℝ ∞ (H ∘ a.Z.symm) (a.Z.symm.trans H).source :=
      c.smooth.comp (a.inverse.mono inter_subset_left) inter_subset_right
    exact b.smooth.comp (hs.mono inter_subset_left) inter_subset_right
  · intro x hx hu
    obtain ⟨hx',hy,hz⟩ := domain hx
    refine b.target _ hz ((c.side _ hy).mpr ((a.side _ (a.Z.map_target hx')).mp ?_))
    rw [a.Z.right_inv hx']
    exact target_nonnegative hu

theorem backward : Transfer (B.j p) (A.j p) (coordinate a b H).symm := by
  constructor
  · have hs : ContDiffOn ℝ ∞ (a.Z ∘ H.symm) (a.Z.symm.trans H).target :=
      a.smooth.comp (c.inverse.mono inter_subset_left) inter_subset_right
    exact hs.comp (b.inverse.mono inter_subset_left) inter_subset_right
  · intro x hx hu
    have hx' : x ∈ b.Z.target := hx.1
    have hy : b.Z.symm x ∈ H.target := hx.2.1
    have hz : H.symm (b.Z.symm x) ∈ a.Z.source := hx.2.2
    refine a.target _ hz ((c.side _ (H.map_target hy)).mp ?_)
    rw [H.right_inv hy]
    refine (b.side _ (b.Z.map_target hx')).mp ?_
    rw [b.Z.right_inv hx']
    exact target_nonnegative hu

def homeo (c : Comparison (a.Z.source ∩ b.Z.source) a.G b.G H) :
    OpenPartialHomeomorph M P := c.forward.homeo c.backward

theorem center_mem : A.j p ∈ c.homeo.source := by
  refine ⟨mem_extChartAt_source _,c.domain_of_mem ?_ ?_⟩
  · rw [← a.center]
    exact a.Z.map_source a.zero
  · rw [← a.center,a.Z.left_inv a.zero]
    exact c.center

theorem derivative (x : X) (hx : x ∈ (coordinate a b H).source) (u : X) :
    fderiv ℝ (coordinate a b H) x u =
      fderiv ℝ b.Z (H (a.Z.symm x)) (fderiv ℝ H (a.Z.symm x) (fderiv ℝ a.Z.symm x u)) := by
  obtain ⟨hx',hy,hz⟩ := domain hx
  have ha := ((a.inverse.contDiffAt (a.Z.open_target.mem_nhds hx')).differentiableAt
    (by simp)).hasFDerivAt
  have hH := ((c.smooth.contDiffAt (H.open_source.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt
  have hb := ((b.smooth.contDiffAt (b.Z.open_source.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hb.comp x (hH.comp x ha)).fderiv u

theorem metric_coordinate (x : X) (hx : x ∈ (coordinate a b H).source)
    (hu : x ∈ (extChartAt R (A.j p)).target) (u v : X) :
    chartMetric R A.g (A.j p) x u v =
      chartMetric R B.g (B.j p) (coordinate a b H x)
        (fderiv ℝ (coordinate a b H) x u) (fderiv ℝ (coordinate a b H) x v) := by
  obtain ⟨hx',hy,hz⟩ := domain hx
  have ha := a.Z.map_target hx'
  have ht : a.Z.symm x 0 ≤ 0 := (a.side _ ha).mp (by
    rw [a.Z.right_inv hx']; exact target_nonnegative hu)
  have he := c.pull _ hy ht (fderiv ℝ a.Z.symm x u) (fderiv ℝ a.Z.symm x v)
  rw [a.pull _ ha ht,a.Z.right_inv hx',Transfer.derivative_inverse a.smooth a.inverse hx',
    Transfer.derivative_inverse a.smooth a.inverse hx',b.pull _ hz ((c.side _ hy).mpr ht)] at he
  rw [c.derivative x hx,c.derivative x hx]
  exact he

theorem isometry :
    IsometryOn R R A.g B.g c.homeo.source c.homeo ∧
    IsometryOn R R B.g A.g c.homeo.target c.homeo.symm :=
  c.forward.isometry_pair c.backward A.atlas B.atlas c.metric_coordinate

end Comparison
end Local
end Curvature.Einstein.Cap
