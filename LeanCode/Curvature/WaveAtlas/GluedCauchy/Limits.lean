import Curvature.Geometry.Causal
import Curvature.Harmonic.CompactBalls

/-!
# Attainment of both endpoints in clock time

A Lipschitz spatial coordinate in the complete label metric has
a limit along either endpoint filter. Closedness of the product
and the inverse chart carry that limit back to the spacetime.
-/

open Filter MeasureTheory Set IsManifold Manifold Topology
open scoped ENNReal NNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Causal

open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] {g₀ : BilinearField S Y}
    {c V : ℝ} {D : Time.Domain} {γ : ℝ → M}
    {t : M → ℝ} {x : M → Y} {B : Set M}
    (hg : IsRiemannian S g₀) (hc : hg.LengthComplete)
    (hp : IsClosedEmbedding (fun p => (t p,x p)))
    (he : ∀ u ∈ D.carrier, t (γ u) = u)
    (hl : ∀ u v : D, hg.edist (x (γ u)) (x (γ v)) ≤ ENNReal.ofReal V * edist u v)

include hc hp he hl

theorem coordinate_limit {l : Filter D} [l.NeBot] {r : ℝ}
    (hr : Tendsto (fun u : D => u.val) l (𝓝 r)) :
    ∃ p, Tendsto (fun u : D => γ u.val) l (𝓝 p) := by
  letI : EMetricSpace Y := hg.emetric
  letI : CompleteSpace Y := hg.length_complete hc
  have hd : LipschitzWith (Real.toNNReal V) (fun u : D => x (γ u)) := fun u v => hl u v
  have hu : _root_.Cauchy l :=
    isUniformEmbedding_subtype_val.isUniformInducing.cauchy_map_iff.mp hr.cauchy_map
  obtain ⟨y,hy⟩ := cauchy_map_iff_exists_tendsto.mp (hu.map hd.uniformContinuous)
  have ht : Tendsto (fun u : D => t (γ u)) l (𝓝 r) := hr.congr' (.of_forall fun u =>
    (he _ u.property).symm)
  have h := ht.prodMk_nhds hy
  obtain ⟨p,hp'⟩ := hp.isClosed_range.mem_of_tendsto h
    (.of_forall fun u => mem_range_self (γ u.val))
  refine ⟨p,hp.tendsto_nhds_iff.mpr ?_⟩
  change (t p,x p) = (r,y) at hp'
  rw [hp']
  exact h

theorem full_range (hi : Inextendible B D γ)
    (hsub : D.carrier ⊆ Icc 0 c)
    (hend : ∀ p ∈ B, t p = 0 ∨ t p = c) : D.carrier = Icc 0 c := by
  obtain ⟨a,ha,b,hb,hab⟩ := D.proper
  letI : Nonempty D := ⟨⟨a,ha⟩⟩
  have hm : Monotone (fun u : D => u.val) := fun _ _ h => h
  have lo : BddBelow (range fun u : D => u.val) :=
    ⟨0,by rintro _ ⟨u,rfl⟩; exact (hsub u.property).1⟩
  have up : BddAbove (range fun u : D => u.val) :=
    ⟨c,by rintro _ ⟨u,rfl⟩; exact (hsub u.property).2⟩
  have h₁ := coordinate_limit hg hc hp he hl (tendsto_atBot_ciInf hm lo)
  have h₂ := coordinate_limit hg hc hp he hl (tendsto_atTop_ciSup hm up)
  obtain ⟨u,hu,hu'⟩ := hi.lower.resolve_right (not_not.mpr h₁)
  obtain ⟨v,hv,hv'⟩ := hi.upper.resolve_right (not_not.mpr h₂)
  have hlt : u < v := lt_of_le_of_lt (hu.2 ha) (hab.trans_le (hv.2 hb))
  have hl' := hend _ hu'
  have hr' := hend _ hv'
  rw [he _ hu.1] at hl'
  rw [he _ hv.1] at hr'
  have hu₀ := hl'.resolve_right (ne_of_lt (hlt.trans_le (hsub hv.1).2))
  have hv₀ := hr'.resolve_left (ne_of_gt ((hsub hu.1).1.trans_lt hlt))
  exact Subset.antisymm hsub (D.connected.out (hu₀ ▸ hu.1) (hv₀ ▸ hv.1))

end Curvature.Causal
