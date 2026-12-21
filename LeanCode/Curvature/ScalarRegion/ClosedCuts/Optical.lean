import Curvature.ScalarRegion.ClosedCuts.Domain
import Curvature.ScalarRegion.ClosedCuts.Germs

/-!
# Recovering the smooth null lapse and generator

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). Smoothness of the
phase and the normalized differential suffice. Smoothness of the two
factors in that differential follows, even on an allowed cap.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

private theorem inv_germ {S : Set ChartPoint} {p : ChartPoint} {f : ChartPoint → ℝ}
    (h : Germ S p f) (hp : p ∈ S) (hn : f p ≠ 0) : Germ S p (fun y => (f y)⁻¹) := by
  obtain ⟨g,U,ho,hu,hg,he⟩ := h
  have hv : IsOpen (U ∩ g ⁻¹' ({0} : Set ℝ)ᶜ) :=
    hg.continuousOn.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl
  refine ⟨fun q => (g q)⁻¹,_,hv,⟨hu,(he ⟨hp,hu⟩).trans_ne hn⟩,
    (hg.mono inter_subset_left).inv (fun _ hx => hx.2),?_⟩
  exact fun _ hx => congrArg Inv.inv (he ⟨hx.1,hx.2.1⟩)

namespace Optical
variable {R : CutData} {b : ℝ} {W : Set ChartPoint}

/-- The smoothness of the multiplier and the generator are consequences
of the differential identity on the relative neighbourhood. -/
def ofPhase (v : ℝ) (ho : IsOpen W) (hs : W ⊆ R.tube) (hk : R.untilTime b ⊆ W)
    (u B : ChartPoint → ℝ) (N : ChartPoint → ChartPoint)
    (hu : ChartSmooth (W ∩ R.allowed) u)
    (hb : ∀ p ∈ W ∩ R.allowed, 0 < B p)
    (hn : ∀ p ∈ W ∩ R.allowed, R.g p (N p) (N p) = 1)
    (ht : ∀ p ∈ W ∩ R.allowed, R.g p (R.T p) (N p) = 0)
    (hd : ∀ p ∈ W ∩ R.allowed, ∀ X, fderivWithin ℝ u (W ∩ R.allowed) p X =
      (B p)⁻¹ * R.g p (R.T p + N p) X) : Optical R b := by
  let S := W ∩ R.allowed
  let L := fun p => R.T p + N p
  let d := fderivWithin ℝ u S
  have sub : S ⊆ R.O := fun _ h => ⟨hs h.1,h.2⟩
  have hD (p) (hp : p ∈ S) : Germ S p d :=
    Germ.derivative (hu p hp) (R.optics W ho hs).unique
  have he (p) (hp : p ∈ S) : -d p (R.T p) = (B p)⁻¹ := by
    unfold d
    rw [hd p hp,R.symm (sub hp),map_add,R.unit p (sub hp),ht p hp,add_zero,mul_neg_one,neg_neg]
  have hB : ChartSmooth S B := by
    intro p hp
    have H := Germ.neg (Germ.apply (hD p hp) (Germ.restrict (R.smoothT p (sub hp)) sub))
    obtain ⟨G,U,hu,hp',hG,hg⟩ := inv_germ H hp ((he p hp).trans_ne (inv_ne_zero (hb p hp).ne'))
    refine ⟨G,U,hu,hp',hG,fun q hq => (hg hq).trans ?_⟩
    dsimp only
    rw [he q hq.1,inv_inv]
  have hL : ChartSmooth S L := by
    intro p hp
    have hv := Germ.restrict (R.smooth_inverse p (sub hp)) sub
    obtain ⟨G,U,hu,hp',hG,hg⟩ := Germ.smul (hB p hp) (Germ.apply hv (hD p hp))
    refine ⟨G,U,hu,hp',hG,fun q hq => (hg hq).trans ?_⟩
    have hd' : d q = (B q)⁻¹ • R.g q (L q) := ContinuousLinearMap.ext (hd q hq.1)
    dsimp only
    rw [hd',map_smul,(R.invertible (sub hq.1)).inverse_apply_self,smul_smul,
      mul_inv_cancel₀ (hb q hq.1).ne',one_smul]
  refine ⟨W,ho,hs,hk,⟨u,B,L,hu,hB,hL,hb,?_,hd,?_⟩,v⟩
  · intro p hp
    change R.g p (R.T p + N p) (R.T p + N p) = 0
    simp only [map_add,add_apply,R.symm (sub hp) (N p) (R.T p),hn p hp,ht p hp,R.unit p (sub hp)]
    norm_num
  · intro p hp
    change -R.g p (R.T p) (R.T p + N p) = 1
    rw [map_add,R.unit p (sub hp),ht p hp,add_zero,neg_neg]

end Optical
end Curvature.ScalarRegion
