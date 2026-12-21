import Curvature.Parabolic.Continuation.Windows.Basic
import Curvature.Parabolic.Pointwise

/-!
# Agreement of the full jets on a common subinterval

For `st:fd023-1:restart-windows` restrict both jets to an interval
of positive length. Uniqueness there includes both faces. This
also identifies every time derivative in every Sobolev order.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Sobolev (Domain Hs)
open Pointwise (Point strip Family)
variable {d : ℕ} {a b c e u v : ℝ} {hab : a < b} {hce : c < e} {U : Set (Domain d)}

structure SameJet (F : Family hab U) (G : Family hce U) (s : ℝ) : Prop where
  value : ∀ l ∈ U, ∀ x, F.value (l,s,x) = G.value (l,s,x)
  mixed : ∀ l ∈ U, ∀ x, ∀ n : ℕ, iteratedFDerivWithin ℝ n F.value (strip a b U) (l,s,x) =
    iteratedFDerivWithin ℝ n G.value (strip c e U) (l,s,x)
  order : ∀ l ∈ U, ∀ i j, F.sectionAt i j l s = G.sectionAt i j l s

variable {F : Family hab U} {G : Family hce U} {s : ℝ}

theorem SameJet.symm (h : SameJet F G s) : SameJet G F s :=
  ⟨fun l hl x => (h.value l hl x).symm,fun l hl x n => (h.mixed l hl x n).symm,
    fun l hl i j => (h.order l hl i j).symm⟩

theorem SameJet.trans {w z : ℝ} {hw : w < z} {H : Family hw U}
    (h : SameJet F G s) (h' : SameJet G H s) : SameJet F H s :=
  ⟨fun l hl x => (h.value l hl x).trans (h'.value l hl x),
    fun l hl x n => (h.mixed l hl x n).trans (h'.mixed l hl x n),
    fun l hl i j => (h.order l hl i j).trans (h'.order l hl i j)⟩

theorem same_order {l : Domain d} (hl : l ∈ U) (hf : s ∈ Icc a b) (hg : s ∈ Icc c e)
    (he : ∀ x, F.value (l,s,x) = G.value (l,s,x)) (j : ℕ) :
    F.sectionAt 0 j l s = G.sectionAt 0 j l s := by
  apply Hs.realPhysical_injective (Nat.cast_nonneg j)
  apply Lp.ext
  rw [show F.sectionAt 0 j l s = F.V 0 j l ⟨s,hf⟩ from F.sectionAt_coe _ _ l ⟨s,hf⟩,
    show G.sectionAt 0 j l s = G.V 0 j l ⟨s,hg⟩ from G.sectionAt_coe _ _ l ⟨s,hg⟩]
  exact (F.time_ae hl hf 0 j).symm.trans
    ((EventuallyEq.of_eq (funext he)).trans (G.time_ae hl hg 0 j))

theorem same_jet (huv : u < v) (hf : Icc u v ⊆ Icc a b) (hg : Icc u v ⊆ Icc c e)
    (he : EqOn F.value G.value (strip u v U)) (hs : s ∈ Icc u v) : SameJet F G s := by
  have hud : UniqueDiffOn ℝ (strip u v U) :=
    F.open_set.uniqueDiffOn.prod ((uniqueDiffOn_Icc huv).prod uniqueDiffOn_univ)
  refine ⟨fun l hl x => he (show (l,s,x) ∈ strip u v U from ⟨hl,hs,mem_univ _⟩),?_,?_⟩
  · intro l hl x n
    have hz : (l,s,x) ∈ strip u v U := ⟨hl,hs,mem_univ _⟩
    have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
    have hf' : strip u v U ⊆ strip a b U := prod_mono Subset.rfl (prod_mono hf Subset.rfl)
    have hg' : strip u v U ⊆ strip c e U := prod_mono Subset.rfl (prod_mono hg Subset.rfl)
    rw [← iteratedFDerivWithin_subset hf' hud F.unique (F.joint.of_le hn) hz,
        ← iteratedFDerivWithin_subset hg' hud G.unique (G.joint.of_le hn) hz]
    exact iteratedFDerivWithin_congr he hz n
  · intro l hl i j
    suffices h : EqOn (F.sectionAt i j l) (G.sectionAt i j l) (Icc u v) from h hs
    induction i with
    | zero =>
      intro t ht
      exact same_order hl (hf ht) (hg ht) (fun x =>
        he (show (l,t,x) ∈ strip u v U from ⟨hl,ht,mem_univ _⟩)) j
    | succ i ih =>
      intro t ht
      have hd := ((F.section_derivative i j hl (hf ht)).mono hf).congr_of_mem ih.symm ht
      exact (hd.derivWithin (uniqueDiffOn_Icc huv t ht)).symm.trans
        (((G.section_derivative i j hl (hg ht)).mono hg).derivWithin (uniqueDiffOn_Icc huv t ht))

end Curvature.Parabolic.Continuation.Windows
