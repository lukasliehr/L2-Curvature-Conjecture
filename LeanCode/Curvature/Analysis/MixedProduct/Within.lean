import Curvature.Analysis.MixedProduct.Open
import Curvature.Geometry.CapJets

/-!
# Mixed derivatives on a slab, including both caps

The within-set derivatives are evaluated on all ambient directions.
They agree with ordinary derivatives in the interior. On a domain
contained in the closure of its interior, continuity therefore
propagates the formula to every included boundary point.
-/

open Filter Set Curvature.Sobolev
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Mixed

variable {V E F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {d : ℕ} {U : Set V} {x : V}
    {f : V → E} {g : V → F}

/-- Within-set multi-index derivative, as a value of the full ambient jet. -/
def derivsWithin (D : Fin d → V) (α : MultiIndex d) (f : V → E) (U : Set V) (x : V) : E :=
  iteratedFDerivWithin ℝ ((word α).map D).length f U x ((word α).map D).get

theorem continuousOn_derivsWithin (D : Fin d → V) (α : MultiIndex d)
    (hU : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (derivsWithin D α f U) U := by
  let l := (word α).map D
  have hc := hf.continuousOn_iteratedFDerivWithin
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl l.length) hU
  exact (ContinuousMultilinearMap.apply ℝ _ E l.get).continuous.comp_continuousOn hc

theorem derivsWithin_eq (D : Fin d → V) (α : MultiIndex d)
    (hU : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ interior U) :
    derivsWithin D α f U x = derivs D α f x := by
  let l := (word α).map D
  have hh : ContDiffOn ℝ l.length f U :=
    hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have he := directional_eq_iteratedFDeriv isOpen_interior (hh.mono interior_subset)
    le_rfl l.get hx
  rw [List.ofFn_get] at he
  unfold derivsWithin
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (hh.contDiffAt (mem_interior_iff_mem_nhds.mp hx))
    (interior_subset hx)]
  exact he.symm

/-- An ambient smooth extension has precisely the within-set jet, in all
directions, independently of the values outside the domain. -/
theorem derivsWithin_extension (D : Fin d → V) (α : MultiIndex d)
    (hU : UniqueDiffOn ℝ U) (hx : x ∈ U) {f' : V → E} {W : Set V} (hW : IsOpen W)
    (hxW : x ∈ W) (hf' : ContDiffOn ℝ ∞ f' W) (he : f =ᶠ[𝓝[U] x] f') :
    derivsWithin D α f U x = derivs D α f' x := by
  let l := (word α).map D
  have hh : ContDiffOn ℝ l.length f' W :=
    hf'.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have hp := directional_eq_iteratedFDeriv hW hh le_rfl l.get hxW
  rw [List.ofFn_get] at hp
  unfold derivsWithin
  rw [he.iteratedFDerivWithin_eq (he.eq_of_nhdsWithin hx),
    iteratedFDerivWithin_eq_iteratedFDeriv hU (hh.contDiffAt (hW.mem_nhds hxW)) hx]
  exact hp.symm

/-- Extend the open-set formula by continuity, without differentiating
a value chosen off the domain at a boundary point. -/
theorem product_within (B : E →L[ℝ] F →L[ℝ] G) (D : Fin d → V)
    (hU : UniqueDiffOn ℝ U) (hdense : U ⊆ closure (interior U))
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (α : MultiIndex d) :
    EqOn (derivsWithin D α (fun y => B (f y) (g y)) U)
      (fun x => ∑ β ∈ subindices α, binomial α β •
        B (derivsWithin D β f U x) (derivsWithin D (α - β) g U x)) U := by
  let lhs := derivsWithin D α (fun y => B (f y) (g y)) U
  let rhs := fun x => ∑ β ∈ subindices α, binomial α β •
    B (derivsWithin D β f U x) (derivsWithin D (α - β) g U x)
  have hl : ContinuousOn lhs U :=
    continuousOn_derivsWithin D α hU (smooth_product B hf hg)
  have hr : ContinuousOn rhs U := by
    refine continuousOn_finsetSum _ fun β _ => ?_
    have h₁ := B.continuous.comp_continuousOn (continuousOn_derivsWithin D β hU hf)
    have h₂ := continuousOn_derivsWithin D (α - β) hU hg
    exact (h₁.clm_apply h₂).const_smul (binomial α β)
  have he : EqOn lhs rhs (interior U) := by
    intro x hx
    unfold lhs rhs
    rw [derivsWithin_eq D α hU (smooth_product B hf hg) hx,
      product_open B D isOpen_interior (hf.mono interior_subset) (hg.mono interior_subset) α hx]
    exact Finset.sum_congr rfl fun β _ => by
      rw [derivsWithin_eq D β hU hf hx, derivsWithin_eq D (α - β) hU hg hx]
  intro x hx
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (hdense hx)
  exact tendsto_nhds_unique_of_eventuallyEq ((hl x hx).mono interior_subset)
    ((hr x hx).mono interior_subset) (he.eventuallyEq.filter_mono inf_le_right)

/-- A relatively open part of a closed slab, using ambient space-time coordinates. -/
def slab (a b : ℝ) (Ω : Set V) (W : Set (ℝ × V)) : Set (ℝ × V) :=
  (Icc a b ×ˢ Ω) ∩ W

theorem slab_uniqueDiff {a b : ℝ} (hab : a < b) {Ω : Set V} (hΩ : IsOpen Ω)
    {W : Set (ℝ × V)} (hW : IsOpen W) : UniqueDiffOn ℝ (slab a b Ω W) :=
  ((uniqueDiffOn_Icc hab).prod hΩ.uniqueDiffOn).inter hW

omit [NormedSpace ℝ V] in
theorem slab_subset_closure_interior {a b : ℝ} (hab : a < b) {Ω : Set V} (hΩ : IsOpen Ω)
    {W : Set (ℝ × V)} (hW : IsOpen W) :
    slab a b Ω W ⊆ closure (interior (slab a b Ω W)) := by
  have hsub : W ∩ (Ioo a b ×ˢ Ω) ⊆ interior (slab a b Ω W) := by
    refine interior_maximal ?_ (hW.inter (isOpen_Ioo.prod hΩ))
    exact fun _ h => ⟨⟨Ioo_subset_Icc_self h.2.1, h.2.2⟩, h.1⟩
  intro x hx
  apply closure_mono hsub
  apply hW.inter_closure
  rw [closure_prod_eq, closure_Ioo hab.ne]
  exact ⟨hx.2, hx.1.1, subset_closure hx.1.2⟩

/-- **Lemma 18.3** (`st:fm020-1:mixed-product`) for arbitrary real
bilinear operations on a slab of positive time length. -/
theorem product_slab {a b : ℝ} {Ω : Set V} {W : Set (ℝ × V)}
    {P : ℝ × V → E} {u : ℝ × V → F} (B : E →L[ℝ] F →L[ℝ] G)
    (D : Fin d → ℝ × V) (hab : a < b) (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hP : ContDiffOn ℝ ∞ P (slab a b Ω W)) (hu : ContDiffOn ℝ ∞ u (slab a b Ω W))
    (α : MultiIndex d) :
    EqOn (derivsWithin D α (fun y => B (P y) (u y)) (slab a b Ω W))
      (fun x => ∑ β ∈ subindices α, binomial α β • B
        (derivsWithin D β P (slab a b Ω W) x)
        (derivsWithin D (α - β) u (slab a b Ω W) x)) (slab a b Ω W) :=
  product_within B D (slab_uniqueDiff hab hΩ hW) (slab_subset_closure_interior hab hΩ hW)
    hP hu α

end Curvature.Mixed
