import Curvature.Bel.Region.Shape
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Open representatives along a whole relative chart

For `st:fd021-1:phase`, a single auxiliary real function suffices for
all optical levels, including levels with noncompact intersection
with the terminal slice. Partition of unity selects the prescribed
value on the allowed side and an unconstrained value elsewhere.
-/

open Filter Module Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bel.ChartSmooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Region.Shape} {f : ChartPoint → F}

theorem extend_side {W H : Set ChartPoint} (h : ChartSmooth (W ∩ H) f)
    (ho : IsOpen W) (hc : IsClosed H) :
    ∃ g : ChartPoint → F, ContDiffOn ℝ ∞ g W ∧ EqOn g f (W ∩ H) := by
  classical
  let V : Opens ChartPoint := ⟨W,ho⟩
  letI : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace ChartPoint V
  let t (x : V) : Set F := if x.val ∈ H then {f x.val} else univ
  have hcx : ∀ x : V, Convex ℝ (t x) := by
    intro x; unfold t; split
    · exact convex_singleton _
    · exact convex_univ
  have hl (x : V) : ∃ U ∈ 𝓝 x, ∃ g : V → F, ContMDiffOn 𝓘(ℝ,ChartPoint) 𝓘(ℝ,F) ∞ g U ∧
      ∀ y ∈ U, g y ∈ t y := by
    by_cases hx : x.val ∈ H
    · obtain ⟨g,D,hd,hx',hg,he⟩ := h x.val ⟨x.property,hx⟩
      refine ⟨Subtype.val ⁻¹' D,(hd.preimage continuous_subtype_val).mem_nhds hx',
        fun z => g z.val,?_,fun y hy => ?_⟩
      · exact (contMDiffOn_iff_contDiffOn.mpr hg).comp
          contMDiff_subtype_val.contMDiffOn (fun _ hz => hz)
      · unfold t
        split
        · rename_i hY
          exact mem_singleton_iff.mpr (he ⟨⟨y.property,hY⟩,hy⟩)
        · exact mem_univ _
    · exact ⟨Subtype.val ⁻¹' Hᶜ,
        (hc.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx,
        fun _ => 0,contMDiffOn_const,fun y hy => by unfold t; rw [if_neg hy]; exact mem_univ _⟩
  obtain ⟨G,hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ,ChartPoint) (n := ⊤) hcx hl
  let g (x : ChartPoint) := if hx : x ∈ W then G ⟨x,hx⟩ else 0
  have he (y : V) : g y = G y := dif_pos y.property
  refine ⟨g,ho.contDiffOn_iff.mpr (fun x hx => ?_), fun x hx => ?_⟩
  · have hh : ContMDiffAt 𝓘(ℝ,ChartPoint) 𝓘(ℝ,F) ∞ g x := by
      apply (contMDiffAt_subtype_iff (x := (⟨x,hx⟩ : V))).mp
      exact (G.contMDiff _).congr_of_eventuallyEq (.of_forall he)
    exact hh.contDiffAt
  · have hh := hG ⟨x,hx.1⟩
    unfold t at hh
    rw [if_pos hx.2,mem_singleton_iff] at hh
    exact (he ⟨x,hx.1⟩).trans hh

theorem extend_chart (h : ChartSmooth S.O f) (ho : IsOpen S.W) :
    ∃ g : ChartPoint → F, ContDiffOn ℝ ∞ g S.W ∧ EqOn g f S.O :=
  extend_side h ho S.allowed_closed

theorem derivative_eq {W O : Set ChartPoint} {p : ChartPoint} {g : ChartPoint → F}
    (hu : UniqueDiffOn ℝ O) (ho : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    (he : EqOn g f (O ∩ W)) (hp : p ∈ O) (hw : p ∈ W) :
    fderivWithin ℝ f O p = fderiv ℝ g p := by
  have hh : g =ᶠ[𝓝[O] p] f := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw)] with x hx hx'
    exact he ⟨hx,hx'⟩
  rw [← hh.fderivWithin_eq (he ⟨hp,hw⟩)]
  exact fderivWithin_eq_fderiv (hu p hp)
    ((hg.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp))

end Curvature.Bel.ChartSmooth
