import Curvature.Geometry.Temporal.FullLevel
import Curvature.Geometry.NormalProduct.Global.Level
import Curvature.Geometry.Causal
import Curvature.Introduction.VolumeRadius
import Curvature.Introduction.Maximal

/-!
# Maximal slabs on a compact physical clock interval

The fields of `st:global-maximal:slab` are given before identifying the
time faces. In particular neither the clock identity along a flow line
nor the equality between the two caps and the manifold boundary is a
field. The full level uses the ambient subspace topology.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature

open Harmonic (X)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}

/-- The slice fields are indexed by a predicate, so that a change
of time coordinate can reuse the very same atlas on a level. -/
structure MaximalSlab.Level (hg : IsLorentzian A g) (t : M → ℝ) (L : M → Prop)
    [ChartedSpace X (Subtype L)] [IsManifold S ∞ (Subtype L)] : Prop where
  smooth : ContMDiff S A ∞ (Subtype.val : Subtype L → M)
  spatial : IsRiemannian S (inducedField S A (Subtype.val : Subtype L → M) g)
  complete : spatial.LengthComplete
  maximal : ∀ p : Subtype L, Initial.trace spatial
    (Hypersurface.secondForm S A hg.toSmoothMetric Subtype.val
      (fun q : Subtype L => normal A g t q.val)) p = 0
  normalized : ∀ ε > (0:ℝ), ∃ K : Set (Subtype L), IsCompact K ∧
    ∀ q ∉ K, |lapse A g t q.val - 1| < ε

/-- A maximal slab over `[a,b]`, with the physical clock and the
Cauchy test for its translate. The normal velocity is the one
computed in the ambient metric, even at the included faces. -/
structure MaximalSlab (g : BilinearField A M) (J : Time.Domain) (t : M → ℝ)
    (a b : ℝ) (o : DivCurl.TimeOrientation A g)
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)] : Prop where
  interval : J.carrier = Icc a b
  atlas : HasChartExtensions A A (id : M → M)
  metric : IsLorentzian A g
  vacuum : metric.Vacuum
  clock : SmoothScalar A t
  onto : range t = J.carrier
  timelike : ∀ q, clockSquare A g t q < 0
  past : ∀ q, o.future q (-gradient A g t q)
  level : ∀ s : J, MaximalSlab.Level metric t (fun q => t q = s.val)
  cauchy : ∀ s : J, Causal.Cauchy A g (normal A g t) ((A).boundary M)
    (fun p => t p - a) (s.val - a)
  curve : ∀ p : M, ∃ γ : ℝ → M, γ (t p) = p ∧ ContMDiffOn R A 1 γ J.carrier ∧
    ∀ u ∈ J.carrier, mfderivWithin R A γ J.carrier u (1:ℝ) = normalVelocity A g t (γ u)

namespace MaximalSlab

variable {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

include h

theorem lt : a < b := by
  obtain ⟨x,hx,y,hy,hxy⟩ := J.proper
  rw [h.interval] at hx hy
  exact hx.1.trans_lt (hxy.trans_le hy.2)

theorem values (p : M) : t p ∈ J.carrier := h.onto ▸ mem_range_self p

theorem clock_smooth : ContMDiff A R ∞ t := by
  intro p
  have hp := mem_extChartAt_source (I := A) p
  obtain ⟨τ,D,hτ⟩ := h.clock p p hp
  have hc := (hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hτ.mem)).contMDiffAt
  apply (hc.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds' hp,
    (continuousAt_extChartAt' hp).preimage_mem_nhds (hτ.isOpen.mem_nhds hτ.mem)] with z hz hD
  exact (hτ.agrees _ hz hD).symm

theorem cauchy_time (s : ℝ) (hs : s ∈ J.carrier) :
    Causal.Cauchy A g (normal A g t) ((A).boundary M) t s := by
  intro D γ hγ
  simpa only [sub_left_inj] using h.cauchy ⟨s,hs⟩ D γ hγ

theorem immersion (s : J) (p : Leaf J t s) :
    Function.Injective (mfderiv S A (inclusion J t s) p) := by
  intro u v he
  by_contra hn
  have hp := (h.level s).spatial.positive p (u-v) (sub_ne_zero.mpr hn)
  change 0 < inducedField S A (inclusion J t s) g p (u-v) (u-v) at hp
  rw [inducedField_apply,map_sub,he,sub_self,map_zero] at hp
  exact lt_irrefl _ hp

theorem tangent (s : J) (p : Leaf J t s) :
    LinearMap.range (mfderiv S A (inclusion J t s) p).toLinearMap =
      LinearMap.ker (mvfderiv A t p.val).toLinearMap :=
  h.metric.toSmoothMetric.level_tangent h.clock
    ((h.level s).smooth.mdifferentiable (by simp) p) (h.immersion s p)
    (by simp [X]) (fun q => q.property) (h.timelike p.val)

theorem curve_level {γ : ℝ → M}
    (hc : ContMDiffOn R A 1 γ J.carrier)
    (hv : ∀ u ∈ J.carrier, mfderivWithin R A γ J.carrier u (1:ℝ) = normalVelocity A g t (γ u))
    {s : ℝ} (hs : s ∈ J.carrier) (he : t (γ s) = s) :
    Orbit A g t J.carrier γ :=
  Orbit.of_velocity_at h.metric.toSmoothMetric (h.clock_smooth.of_le (by simp))
    h.timelike J.connected hs he hc hv

theorem orbit (p : M) : ∃ γ : ℝ → M, γ (t p) = p ∧ Orbit A g t J.carrier γ := by
  obtain ⟨γ,hp,hc,hv⟩ := h.curve p
  exact ⟨γ,hp,h.curve_level hc hv (h.values p) (congrArg t hp)⟩

end MaximalSlab
end Curvature
