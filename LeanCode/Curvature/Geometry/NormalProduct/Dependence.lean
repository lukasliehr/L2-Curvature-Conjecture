import Curvature.Geometry.NormalProduct.Global
import Curvature.Geometry.NormalProduct.Dependence.Local
import Curvature.Geometry.NormalProduct.Dependence.Regular

/-!
# Smooth dependence of global normal trajectories

Step 3 of `st:main:normal-product`. The open trajectory representatives
give smooth dependence in the initial coordinates and real final time,
including simultaneous boundary points of both variables. Restriction
at a fixed final time supplies smoothness and all chart extensions.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {Γ : M → ℝ → M} {s : ℝ}
    [FiniteDimensional ℝ E] [IsManifold I 1 M] [T2Space M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] (h : Space I g J t) (ht : SmoothScalar I t)

include h ht

theorem orbit_joint (hΓ : ∀ p, Orbit I g t J.carrier (Γ p)) (h₀ : ∀ p, Γ p (t p) = p)
    (p : M) (hs : s ∈ J.carrier) : JointAt I J Γ p s := by
  apply JointAt.propagate hΓ h₀ h.slab.values _ _ p hs
  · intro q r hr v hv
    have he : Γ (Γ q r) r = Γ q r := by
      have hh := h₀ (Γ q r)
      rwa [(hΓ q).level r hr] at hh
    exact (hΓ _).agree (hΓ q) h ht J.connected J.connected hr hr he ⟨hv,hv⟩
  · intro q
    obtain ⟨L⟩ := h.localFlow ht q
    refine ⟨L,fun y hy r hr => ?_⟩
    exact (hΓ y).agree (L.orbit hy) h ht J.connected L.connected_interval
      (h.slab.values y) (L.mem_interval hy) ((h₀ y).trans (L.initial hy).symm) ⟨hr.2,hr⟩

variable (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)

theorem trajectory_joint (p : M) (hs : s ∈ J.carrier) :
    JointAt I J (h.trajectory ht hall) p s :=
  h.orbit_joint ht (h.trajectory_orbit ht hall) (h.trajectory_initial ht hall) p hs

theorem trajectory_fixed (hs : s ∈ J.carrier) :
    ContMDiff I I ∞ (fun p => h.trajectory ht hall p s) :=
  fun p => JointAt.fixed (u := (⟨s,hs⟩ : J)) (h.trajectory_joint ht hall p hs)

theorem trajectory_extensions (hs : s ∈ J.carrier) :
    HasChartExtensions I I (fun p => h.trajectory ht hall p s) :=
  JointAt.extensions hs (fun p => h.trajectory_joint ht hall p hs)

theorem trajectory_continuous :
    Continuous (fun z : J × M => h.trajectory ht hall z.2 z.1.val) :=
  continuous_iff_continuousAt.mpr fun z =>
    JointAt.continuous (u := z.1) (h.trajectory_joint ht hall z.2 z.1.property)

theorem trajectory_product [IsManifold I ∞ M]
    {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) ∞ N]
    {ι : N → M} {χ : OpenPartialHomeomorph N V} {x : N} {a : M}
    (hι : ContMDiff 𝓘(ℝ, V) I ∞ ι) (hχ : χ ∈ maximalAtlas 𝓘(ℝ, V) ∞ N)
    (hs : s ∈ J.carrier) (hx : x ∈ χ.source)
    (ha : h.trajectory ht hall (ι x) s ∈ (extChartAt I a).source) :
    ∃ R : LabelRep I J (fun z => h.trajectory ht hall (ι z.2) z.1) χ a, (s,χ x) ∈ R.D :=
  (h.trajectory_joint ht hall (ι x) hs).product hι hχ hx ha

theorem trajectory_regular [IsManifold I ∞ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N]
    {ι : N → M} {χ : OpenPartialHomeomorph N X}
    (hι : ContMDiff 𝓘(ℝ, X) I ∞ ι) (hχ : χ ∈ maximalAtlas 𝓘(ℝ, X) ∞ N) (a : M) :
    let F := fun z : ℝ × N => h.trajectory ht hall (ι z.2) z.1
    Parameter.OnBoxes (region I J F χ a) (extChartAt I a ∘ inLabels F χ) :=
  LabelRep.regular fun _ hs _ hx ha => h.trajectory_product ht hall hι hχ hs hx ha

end Curvature.Temporal.Space
