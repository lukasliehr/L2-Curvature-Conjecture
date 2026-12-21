import Curvature.Registration.Graph

/-!
# Graph domains with the lower rim included

For `sc:registration:crossing-cap`, include every spatial label of the
closed ball at the lower time, retaining the original open balls at all
later times. The lower branch stops at the midpoint of the interval.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing
open Harmonic (X)
open Temporal (Model)

variable {M : Type*} [TopologicalSpace M]

def lowerBranch (b T : ℝ) (R : ℝ → ℝ) (ψ : Model → M) : Set M :=
  ψ '' (graphDomain b T R ∩ {z | z.1 ≤ (b+T)/2})

def edgeDomain (b T : ℝ) (R : ℝ → ℝ) : Set Model :=
  graphDomain b T R ∪ ({b} ×ˢ closedBall (0:X) (R b))

structure Extension (t : M → ℝ) (Y : M → Einstein.X) (b T : ℝ) (R : ℝ → ℝ)
    (ψ : Model → M) (η : Model → ℝ) (ψ' : Model → M) (η' : Model → ℝ) : Prop
    extends SectionOn t Y ψ' η' (edgeDomain b T R) where
  old : EqOn ψ' ψ (graphDomain b T R)
  height_old : EqOn η' η (graphDomain b T R)
  limit : ∀ x ∈ closedBall (0:X) (R b), Tendsto (fun s => ψ (s,x)) (𝓝[>] b) (𝓝 (ψ' (b,x)))
  height_limit : ∀ x ∈ closedBall (0:X) (R b), Tendsto (fun s => η (s,x)) (𝓝[>] b) (𝓝 (η' (b,x)))
  negative : ∀ x ∈ closedBall (0:X) (R b), η' (b,x) < 0

variable {b T : ℝ} {R : ℝ → ℝ} {ψ ψ' : Model → M} {η η' : Model → ℝ}
    {t : M → ℝ} {Y : M → Einstein.X}

theorem graph_subset_edge : graphDomain b T R ⊆ edgeDomain b T R := subset_union_left

theorem ball_subset_edge : ballDomain b T R ⊆ edgeDomain b T R := by
  rintro ⟨s,x⟩ ⟨⟨hs,ht⟩,hx⟩
  rcases hs.eq_or_lt with he|he
  · change b = s at he
    subst s
    exact .inr ⟨rfl,by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.le⟩
  · exact .inl ⟨⟨he,ht⟩,hx⟩

theorem edge_mem {x : X} (hx : x ∈ closedBall (0:X) (R b)) : (b,x) ∈ edgeDomain b T R :=
  .inr ⟨rfl,hx⟩

namespace Extension

variable (h : Extension t Y b T R ψ η ψ' η')

include h

theorem cap_continuous : ContinuousOn (fun x => ψ' (b,x)) (closedBall (0:X) (R b)) :=
  h.continuous.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => edge_mem hx)

theorem cap_compact : IsCompact ((fun x => ψ' (b,x)) '' closedBall (0:X) (R b)) :=
  (isCompact_closedBall _ _).image_of_continuousOn h.cap_continuous

theorem cap_injective : InjOn (fun x => ψ' (b,x)) (closedBall (0:X) (R b)) :=
  fun _ hx _ hy he => congrArg Prod.snd
    (h.toSectionOn.injective (edge_mem hx) (edge_mem hy) he)

theorem cap_left {x : X} (hx : x ∈ closedBall (0:X) (R b)) :
    coordinates t Y (ψ' (b,x)) = (b,x) :=
  h.toSectionOn.left _ (edge_mem hx)

theorem on_ball : SectionOn t Y ψ' η' (ballDomain b T R) :=
  ⟨h.continuous.mono ball_subset_edge,h.height_continuous.mono ball_subset_edge,
    fun z hz => h.time z (ball_subset_edge hz),fun z hz => h.value z (ball_subset_edge hz)⟩

end Extension
end Curvature.Registration.Crossing
