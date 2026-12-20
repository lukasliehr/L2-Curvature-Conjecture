import Curvature.Harmonic.Flatten.Coframe
import Curvature.Harmonic.Flatten.Curvature
import Curvature.Harmonic.Flatten.Distance
import Curvature.Harmonic.Flatten.Images
import Curvature.Harmonic.OpenCover
import Curvature.Geometry.LocalInverse

/-!
# Euclidean balls in the distance limit

Lemma 17.47 (`st:fd019-2:chart-lengths`). Integrate the parallel coframe
on a convex domain, then restrict its inverse neighbourhood to a ball.
After the distance comparison, retain a smaller concentric ball so that
the equality of distances holds on the whole new source.
-/

open Filter Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic
open RicciCoordinates (Mat Comparable field)
open Sobolev.Ball (region)

namespace Flatten
variable {U : Set X} {G : X → Mat 3} {z : X} {φ : OpenPartialHomeomorph X X} {r : ℝ}

/-- The restriction is performed on the target. Its two underlying
total maps agree with those of the original chart. -/
def cut (φ : OpenPartialHomeomorph X X) (r : ℝ) :=
  (φ.symm.restrOpen (ball 0 r) isOpen_ball).symm

theorem cut_target (ht : ball 0 r ⊆ φ.target) : (cut φ r).target = ball 0 r :=
  inter_eq_right.mpr ht

theorem cut_source : (cut φ r).source = φ.source ∩ φ ⁻¹' ball 0 r := rfl

theorem flat_chart {Ω : RicciCoordinates.Region₃} {Λ : ℝ} (hΩ : Convex ℝ (Ω : Set X))
    (hc : Comparable Ω Λ G) (hs : ContDiffOn ℝ ∞ G Ω)
    (hr : ∀ x ∈ Ω, RicciCoordinates.ricci G x = 0) (hz : z ∈ Ω) :
    ∃ r φ, IsFlatChart G Ω z r φ := by
  obtain ⟨e,he⟩ := initial_frame hc hz
  obtain ⟨f,hf,hf₀,hd⟩ := coframe_primitive hΩ hz (metric_on hc hs)
    (fun x hx => flat_of_ricci hc hs hx (hr x hx)) e he
  have hi : Function.Injective (fderiv ℝ f z) := by
    intro v w hvw
    apply sub_eq_zero.mp
    by_contra hn
    have h := hd z hz (v-w) (v-w)
    rw [map_sub,hvw,sub_self,inner_zero_left] at h
    exact (field_positive hc hz _ hn).ne h
  obtain ⟨φ,hφ,hzφ,hsub,h₁,h₂⟩ :=
    smoothLocalInverse_of_injective Ω.isOpen hz hf (by simp) hi
  have he₀ : φ z = 0 := (congrFun hφ z).trans hf₀
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp
    (φ.open_target.mem_nhds (he₀ ▸ φ.map_source hzφ : (0 : X) ∈ φ.target))
  have hsφ : (cut φ r).source ⊆ φ.source := fun _ hx => hx.1
  refine ⟨r,cut φ r,hr,hsφ.trans hsub,
    ⟨hzφ,show φ z ∈ ball (0 : X) r by rw [he₀]; exact mem_ball_self hr⟩,
    he₀,cut_target ht,h₁.mono hsφ,h₂.mono (fun _ hx => hx.1),fun x hx v w => ?_⟩
  change ⟪fderiv ℝ φ x v,fderiv ℝ φ x w⟫ = _
  rw [hφ]
  exact hd x (hsub (hsφ hx)) v w

theorem IsFlatChart.quarter (h : IsFlatChart G U z r φ) :
    IsFlatChart G U z (r/4) (cut φ (r/4)) := by
  have hp := h.positive
  have hsub : (cut φ (r/4)).source ⊆ φ.source := fun _ hx => hx.1
  have ht : ball 0 (r/4) ⊆ φ.target := h.target.symm ▸ ball_subset_ball (by linarith : r/4 ≤ r)
  exact ⟨by positivity,hsub.trans h.source,
    ⟨h.center,show φ z ∈ ball (0 : X) (r/4) by rw [h.centered]; exact mem_ball_self (by positivity)⟩,
    h.centered,cut_target ht,h.smooth.mono hsub,h.inverse.mono (fun _ hx => hx.1),
    fun x hx => h.pullback x (hsub hx)⟩

end Flatten
namespace Realization
open Flatten

universe u v w
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}
    {S : Samples hg p r₀ ε A} {Y : Type w} [MetricSpace Y] (R : Realization S Y)

/-- Only uniform convergence on the twice-scale ball is required. -/
structure FlatLimit (S : Samples hg p r₀ ε A) (a : A) (G : X → Mat 3) : Prop where
  smooth : ContDiffOn ℝ ∞ G (ball 0 (2*(r₀/10)))
  comparable : Comparable (region 0 (2*(r₀/10))) (Real.exp ε) G
  ricci : ∀ x ∈ ball 0 (2*(r₀/10)), RicciCoordinates.ricci G x = 0
  uniform : TendstoUniformlyOn (S.matrixTail a) G atTop (ball 0 (2*(r₀/10)))

theorem chart_lengths {a : A} {G : X → Mat 3} (h : FlatLimit S a G)
    (z : X) (hz : z ∈ ball 0 (2*(r₀/10))) :
    ∃ r φ, IsFlatChart G (ball 0 (2*(r₀/10))) z r φ ∧
      ∀ x ∈ φ.source, ∀ y ∈ φ.source, dist (R.F a x) (R.F a y) = dist (φ x) (φ y) := by
  obtain ⟨r,φ,hφ⟩ := flat_chart (convex_ball _ _) h.comparable h.smooth h.ricci hz
  exact ⟨r/4,cut φ (r/4),hφ.quarter,fun _ hx _ hy =>
    R.flat_distance (φ := φ) (r := r) a h.comparable h.uniform hφ hx.1 hy.1 hx.2 hy.2⟩

include R in
theorem charts {G : A → X → Mat 3} (h : ∀ a, FlatLimit S a (G a)) : Flat.Charts Y := by
  intro y
  obtain ⟨a,z,hz,rfl⟩ := R.cover y
  exact chart_at (R.chart_source a) (show EqOn (R.F a) (R.chart a) _ from fun _ _ => rfl)
    (R.chart_lengths (h a)) z hz

theorem smooth_transport {a : A} {G : X → Mat 3} (h : FlatLimit S a G) (H : Y ≃ᵢ X) :
    ∃ χ : OpenPartialHomeomorph X X, χ.source = ball 0 (2*(r₀/10)) ∧
      EqOn χ (H ∘ R.F a) (ball 0 (2*(r₀/10))) ∧
      ContDiffOn ℝ ∞ χ (ball 0 (2*(r₀/10))) ∧ ContDiffOn ℝ ∞ χ.symm χ.target ∧
      ∀ x ∈ ball 0 (2*(r₀/10)), ∀ v w : X,
        ⟪fderiv ℝ χ x v, fderiv ℝ χ x w⟫ = field G x v w :=
  smooth_image (R.chart_source a) (show EqOn (R.F a) (R.chart a) _ from fun _ _ => rfl)
    (R.chart_lengths h) H

end Realization
end Curvature.Harmonic
