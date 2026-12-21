import Curvature.Weighted.Elliptic.Forward.End.Radius
import Curvature.Weighted.Elliptic.Recovery

/-!
# Compact pairs for the central estimate

Steps 2 and 3 of `sc:weighted-elliptic:scalar-critical`. The two
radii of the closed end annulus differ from both radii of the open
set used to compute its buffer. All of these sets are fixed before
either the coefficient metric or the potential is given.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic

open Hilbert.ManifoldEnergy (covector)
open Harmonic (metricMatrix volumeMeasure)
open Sobolev (classicalGradient axis)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {R Λ : ℝ} {C : ℝ≥0∞}


namespace CoreAtlas

variable (A : CoreAtlas M)

def compactK (R : ℝ) : A.Index → Set X
  | .inl i => {x | A.innerRadius i ≤ ‖x‖} ∩ Metric.closedBall 0 (2*R)
  | .inr _ => Metric.closedBall 0 2

def compactO (R : ℝ) : A.Index → Region
  | .inl _ => exterior A.R₀ ⊓ ball (4*R)
  | .inr _ => ⟨Metric.ball 0 3,Metric.isOpen_ball⟩

def compactPlus (R : ℝ) (i : A.Index) := Buffer.plus (A.compactO R i) (A.compactK R i)

theorem compactK_compact (R : ℝ) (i : A.Index) : IsCompact (A.compactK R i) := by
  cases i with
  | inl i => exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  | inr _ => exact isCompact_closedBall _ _

theorem compactO_target (R : ℝ) (i : A.Index) : A.compactO R i ≤ target (A.chart i) := by
  cases i with
  | inl i =>
    change (↑(A.compactO R (.inl i)) : Set X) ⊆ (A.ends i).target
    rw [A.end_target i]
    exact inter_subset_left
  | inr i => exact (A.core_target i).symm.subset

theorem compactO_ball (hR : A.R₀ ≤ R) (i : A.Index) :
    (A.compactO R i : Set X) ⊆ Metric.ball 0 (4*R) := by
  cases i with
  | inl i => exact fun _ hx => mem_ball_zero_iff.mpr hx.2
  | inr i => exact Metric.ball_subset_ball (by linarith [A.radius])

theorem compactK_nonempty (hR : A.R₀ ≤ R) (i : A.Index) : (A.compactK R i).Nonempty := by
  cases i with
  | inl i =>
    have hh : A.innerRadius i < ‖A.minimumPoint i‖ := A.innerRadius_support i (A.minimum_spec i).1.1
    refine ⟨A.minimumPoint i,hh.le,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (A.minimum_bounds i).2.trans (by linarith)
  | inr _ => exact ⟨0,Metric.mem_closedBall_self (by norm_num)⟩

theorem compactK_inside (hR : A.R₀ ≤ R) (i : A.Index) :
    A.compactK R i ⊆ (A.compactO R i : Set X) := by
  cases i with
  | inl i =>
    intro x hx
    refine ⟨(A.innerRadius_mem i).1.trans_le hx.1,?_⟩
    have hh := hx.2
    rw [Metric.mem_closedBall,dist_zero_right] at hh
    exact hh.trans_lt (by linarith [A.radius] : 2*R < 4*R)
  | inr _ => exact Metric.closedBall_subset_ball (by norm_num)

theorem compactK_target (hR : A.R₀ ≤ R) (i : A.Index) :
    A.compactK R i ⊆ (A.chart i).target :=
  (A.compactK_inside hR i).trans (A.compactO_target R i)

theorem compactPlus_compact (R : ℝ) (i : A.Index) : IsCompact (A.compactPlus R i) :=
  Buffer.compact _ (A.compactK_compact R i)

theorem compactPlus_inside (hR : A.R₀ ≤ R) (i : A.Index) :
    A.compactPlus R i ⊆ (A.compactO R i : Set X) :=
  Buffer.inside (A.compactK_compact R i) (A.compactK_nonempty hR i) (A.compactK_inside hR i)

theorem compactPlus_target (hR : A.R₀ ≤ R) (i : A.Index) :
    A.compactPlus R i ⊆ (A.chart i).target :=
  (A.compactPlus_inside hR i).trans (A.compactO_target R i)

end CoreAtlas
end Curvature.Weighted.Elliptic
