import Curvature.Weighted.Elliptic.Arrays
import Curvature.Green.Weak
import Curvature.Sobolev.ThreeSmooth

/-!
# The partition cutoff and its Euclidean derivative

For `st:weighted-elliptic-a:AE-complete`, extend the partition
functions by zero on the coordinate space. Their actual gradients
are compactly supported, including on each exterior chart.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Weighted.Elliptic

open Sobolev (classicalGradient HasWeakDeriv HasWeakGradient axis)
open Green (Covector entries)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]


namespace CoreAtlas

variable (A : CoreAtlas M) (i : A.Index)

def energyCutoff := A.scalarPiece (fun _ => 1) i

theorem energyCutoff_on {x : X} (hx : x ∈ (A.chart i).target) :
    A.energyCutoff i x = A.ζ i ((A.chart i).symm x) :=
  (A.scalarPiece_on i _ hx).trans (mul_one _)

theorem energyCutoff_off {x : X} (hx : x ∉ A.chart i '' tsupport (A.ζ i)) :
    A.energyCutoff i =ᶠ[𝓝 x] 0 :=
  ((A.closed_image i).isOpen_compl.eventually_mem hx).mono fun _ hy => A.piece_off i _ hy

theorem energyCutoff_smooth : ContDiff ℝ ∞ (A.energyCutoff i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ (A.chart i).target
  · have hh := (A.chart i).open_target.mem_nhds hx
    apply ((A.cutoff_smooth i).contDiffAt hh).congr_of_eventuallyEq
    exact ((A.chart i).open_target.eventually_mem hx).mono (fun _ hy => A.energyCutoff_on i hy)
  exact contDiffAt_const.congr_of_eventuallyEq
    (A.energyCutoff_off i (fun h => hx (A.image_target i h)))

theorem energyCutoff_bound : MemLp (A.energyCutoff i) ⊤ volume := by
  refine memLp_top_of_bound (A.energyCutoff_smooth i).continuous.aestronglyMeasurable 1
    (.of_forall fun x => ?_)
  by_cases hx : x ∈ (A.chart i).target
  · rw [A.energyCutoff_on i hx,Real.norm_of_nonneg (A.range i _).1]
    exact (A.range i _).2
  rw [(A.energyCutoff_off i (fun h => hx (A.image_target i h))).eq_of_nhds,Pi.zero_apply,
    norm_zero]
  exact zero_le_one

theorem gradient_zero_of_constant {x : X} {f : X → ℝ} {a : ℝ}
    (h : f =ᶠ[𝓝 x] (fun _ => a)) : classicalGradient f x = 0 := by
  ext j
  simp [classicalGradient,h.fderiv_eq]

theorem energyCutoff_constant {x : X} (hx : 2*A.R₀ < ‖x‖) :
    ∃ a : ℝ, A.energyCutoff i =ᶠ[𝓝 x] (fun _ => a) := by
  cases i with
  | inl i =>
    refine ⟨1,?_⟩
    filter_upwards [(isOpen_lt continuous_const continuous_norm).eventually_mem hx] with y hy
    change 2*A.R₀ < ‖y‖ at hy
    have ht := (A.end_mem i).mpr (show A.R₀ < ‖y‖ by linarith [A.radius])
    rw [A.energyCutoff_on (.inl i) ht]
    apply A.plateau
    refine ⟨(A.ends i).map_target ht,?_⟩
    change 2*A.R₀ < ‖A.ends i ((A.ends i).symm y)‖
    rwa [(A.ends i).right_inv ht]
  | inr j =>
    refine ⟨0,A.energyCutoff_off _ ?_⟩
    rintro ⟨p,hp,rfl⟩
    have ht := mem_ball_zero_iff.mp (show A.chart (.inr j) p ∈ Metric.ball (0:X) 2 from
      (A.core_support j hp).2)
    linarith [A.radius]

theorem energyCutoff_compact : HasCompactSupport (classicalGradient (A.energyCutoff i)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) (2*A.R₀))
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  obtain ⟨_,he⟩ := A.energyCutoff_constant i h
  exact hx (gradient_zero_of_constant he)

theorem energyCutoff_three : MemLp (classicalGradient (A.energyCutoff i)) 3 volume :=
  (Sobolev.classicalGradient_continuous ((A.energyCutoff_smooth i).of_le (by simp))).memLp_of_hasCompactSupport
     (A.energyCutoff_compact i)

end CoreAtlas
end Curvature.Weighted.Elliptic
