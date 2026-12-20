import Curvature.Extension.Classical.Boundary.Weak.Smooth
import Curvature.Extension.Classical.Residual.Inverse

/-!
# Translation paths of the selected pair and the correction

Part 8, Proposition 42.9 (`st:classical-extension:smooth`). The two
smooth representatives work simultaneously at every order. The
multi-index sum uses the low norm of the actual differentiated class,
including when the path takes values in the trace-free subspace.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff Topology

namespace Curvature.Extension.Classical.Boundary

open Weighted Sobolev
attribute [local instance] Residual.correctionReal Residual.pairReal

variable {m : ℕ} {u : P} {F : X → P} {v w : X → Sym}

/-- Smooth representatives of the two low-space classes. -/
structure SmoothPair (u : P) (v w : X → Sym) : Prop where
  upper : ContDiff ℝ ∞ v
  lower : ContDiff ℝ ∞ w
  upper_ae : v =ᵐ[volume] u.fst.repr
  lower_ae : w =ᵐ[volume] u.snd.repr

theorem SmoothPair.unique (h : SmoothPair u v w) {v' w' : X → Sym} (h' : SmoothPair u v' w') :
    v = v' ∧ w = w' :=
  ⟨Measure.eq_of_ae_eq (h.upper_ae.trans h'.upper_ae.symm) h.upper.continuous h'.upper.continuous,
   Measure.eq_of_ae_eq (h.lower_ae.trans h'.lower_ae.symm) h.lower.continuous h'.lower.continuous⟩

theorem SmoothPair.class_unique (h : SmoothPair u v w) {u' : P} (h' : SmoothPair u' v w) :
    u = u' := by
  apply (WithLp.equiv 2 (A Sym × T Sym)).injective
  apply Prod.ext
  · exact Space.ext (ae_restrict_of_ae (h.upper_ae.symm.trans h'.upper_ae))
  · exact Space.ext (ae_restrict_of_ae (h.lower_ae.symm.trans h'.lower_ae))

private theorem pathProjection {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : Y →L[ℝ] Z) {F : X → Y}
    (hF : ContDiffAt ℝ ∞ F 0) : ContDiffAt ℝ ∞ (T ∘ F) 0 :=
  T.contDiff.contDiffAt.comp _ hF

private theorem pair_slot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {s : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι}
    (T : P →L[ℝ] Space L E ν) (hT : ∀ h u, T (translateP h u) = translateSpace h (T u))
    (hF : ContDiffAt ℝ ∞ F 0) (he : ∀ᶠ h in 𝓝 0, F h = translateP h u) :
    ∃ g : X → E, ContDiff ℝ ∞ g ∧ g =ᵐ[volume] (T u).repr ∧
      ∀ m : ℕ, ∀ α : JetIndex m, (T (pathPartial F α)).repr =ᵐ[volume]
        directional (coordinateDirections α.val) g := by
  have hs := pathProjection (Y := P) (Z := Space L E ν) T hF
  have ht : ∀ᶠ h in 𝓝 0, (T (F h)).repr =ᵐ[volume] translate h (T u).repr := by
    filter_upwards [he] with h hh
    rw [hh, hT]
    exact translateSpace_repr _ _
  obtain ⟨g, ⟨hg, hge⟩, -⟩ := translation_smooth (u := T u) hs ht
  refine ⟨g, hg, hge, fun m α ↦ ?_⟩
  rw [← pathPartial_comp T hF]
  exact translation_partial_repr (u := T u) hs ht hg hge α

theorem translation_pair (hF : ContDiffAt ℝ ∞ F 0)
    (he : ∀ᶠ h in 𝓝 0, F h = translateP h u) :
    ∃ v w : X → Sym, SmoothPair u v w ∧
      ∀ m : ℕ, ∀ α : JetIndex m, SmoothPair (pathPartial F α)
        (directional (coordinateDirections α.val) v) (directional (coordinateDirections α.val) w) := by
  let L : P →L[ℝ] A Sym := WithLp.fstL 2 ℝ (A Sym) (T Sym)
  let M : P →L[ℝ] T Sym := WithLp.sndL 2 ℝ (A Sym) (T Sym)
  obtain ⟨v, hv, hva, hvd⟩ := pair_slot (E := Sym) (L := orderedLayout 2) (ν := -1/2) L
    (fun _ _ ↦ rfl) hF he
  obtain ⟨w, hw, hwa, hwd⟩ := pair_slot (E := Sym) (L := orderedLayout 1) (ν := -3/2) M
    (fun _ _ ↦ rfl) hF he
  exact ⟨v, w, ⟨hv, hw, hva, hwa⟩, fun m α ↦
    ⟨directional_contDiff hv _, directional_contDiff hw _, (hvd m α).symm, (hwd m α).symm⟩⟩

theorem projected_translation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y →L[ℝ] P) {G : X → Y} (hG : ContDiffAt ℝ ∞ G 0)
    (he : ∀ᶠ h in 𝓝 0, L (G h) = translateP h u) :
    ∃ v w : X → Sym, SmoothPair u v w ∧
      ∀ m : ℕ, ∀ α : JetIndex m, SmoothPair (L (pathPartial G α))
        (directional (coordinateDirections α.val) v) (directional (coordinateDirections α.val) w) := by
  have hs := pathProjection (Y := Y) (Z := P) L hG
  obtain ⟨v, w, hv, hd⟩ := translation_pair (u := u) hs he
  refine ⟨v, w, hv, fun m α ↦ ?_⟩
  have h := hd m α
  rw [pathPartial_comp (Y := Y) (Z := P) L hG α] at h
  exact h

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 600000 in
theorem translation_correction {z : Correction} {G : X → Correction}
    (hG : ContDiffAt ℝ ∞ G 0) (he : ∀ᶠ h in 𝓝 0, G h = translateCorrection h z) :
    ∃ v w : X → Sym, SmoothPair z.val v w ∧
      ∀ m : ℕ, ∀ α : JetIndex m, SmoothPair (pathPartial G α).val
        (directional (coordinateDirections α.val) v) (directional (coordinateDirections α.val) w) :=
  @projected_translation z.val Correction _ Residual.correctionReal correctionSpace.subtypeL G hG
    (he.mono fun _ hx ↦ congrArg Subtype.val hx)

theorem combined_path_sum {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {G : X → Y} {F : X → Z} {C : ℝ}
    (h : ∀ n ≤ m, ‖iteratedFDeriv ℝ n G 0‖ + ‖iteratedFDeriv ℝ n F 0‖ ≤ C) :
    (∑ α : JetIndex m, (‖pathPartial G α‖ + ‖pathPartial F α‖)) ≤ Fintype.card (JetIndex m) * C := by
  have hb (α : JetIndex m) : ‖pathPartial G α‖ + ‖pathPartial F α‖ ≤ C := by
    let j := (sortedWord α).1.val
    let v := axis ∘ (sortedWord α).2
    have hu : ∏ i, ‖v i‖ = 1 := by simp [v]
    have h₁ := (iteratedFDeriv ℝ j G 0).le_opNorm v
    have h₂ := (iteratedFDeriv ℝ j F 0).le_opNorm v
    rw [hu, mul_one] at h₁ h₂
    exact (add_le_add h₁ h₂).trans (h j (Nat.le_of_lt_succ (sortedWord α).1.isLt))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun α _ ↦ hb α)

end Curvature.Extension.Classical.Boundary
