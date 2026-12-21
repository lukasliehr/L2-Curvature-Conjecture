import Curvature.Geometry.Causal.Basic

/-!
# Reversal and translation of causal pieces

Both derivative formulas hold on the entire closed piece, including the
endpoints. A reversal changes the sign of the velocity and the normal.

See `st:classical-assembly:setting`.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Causal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {T T' : ∀ p : M, TangentSpace I p} {γ : ℝ → M} {a b c d : ℝ}

theorem Piece.comp (h : Piece I g T γ a b) {φ : ℝ → ℝ} (hc : c < d)
    (hs : ContDiff ℝ 1 φ) (hm : MapsTo φ (Icc c d) (Icc a b))
    {l : ℝ →L[ℝ] ℝ} (hl : ∀ u, HasFDerivAt φ l u)
    (ho : ∀ (p : M) (V : ℝ →L[ℝ] TangentSpace I p),
      Future I g T p (V 1) → Future I g T' p (V (l 1))) :
    Piece I g T' (γ ∘ φ) c d := by
  have hφ := contMDiffOn_iff_contDiffOn.mpr (hs.contDiffOn (s := Icc c d))
  refine ⟨hc,h.smooth.comp hφ hm,fun u hu => ?_⟩
  have hd := h.smooth.mdifferentiableOn (by simp) _ (hm hu)
  have he := hφ.mdifferentiableOn (by simp) _ hu
  rw [mfderivWithin_comp u hd he hm ((uniqueDiffOn_Icc hc).uniqueMDiffOn u hu)]
  change Future I g T' (γ (φ u)) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) (φ u)
    (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (Icc c d) u (1:ℝ)))
  rw [mfderivWithin_eq_fderivWithin,
    (hl u).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hc u hu)]
  exact ho _ _ (h.tangent _ (hm hu))

theorem Piece.reverse (h : Piece I g T γ a b) :
    Piece I g (-T) (fun x => γ (-x)) (-b) (-a) := by
  refine h.comp (φ := fun x => -x) (neg_lt_neg h.lt) (by fun_prop)
    (fun u hu => ⟨le_neg.mpr hu.2, neg_le.mp hu.1⟩)
    (fun u => (hasFDerivAt_id (𝕜 := ℝ) u).neg) ?_
  intro p V hv
  simpa only [neg_apply,ContinuousLinearMap.id_apply,map_neg] using hv.neg

theorem Piece.shift {r : ℝ} (h : Piece I g T γ (a+r) (b+r)) :
    Piece I g T (fun x => γ (x+r)) a b := by
  refine h.comp (φ := fun x => x+r) (lt_of_add_lt_add_right h.lt) (by fun_prop)
    (fun u hu => ⟨add_le_add_left hu.1 r,add_le_add_left hu.2 r⟩)
    (fun u => (hasFDerivAt_id (𝕜 := ℝ) u).add_const r) ?_
  exact fun _ _ hV => hV

theorem Pieces.reverse (h : Pieces I g T γ a b) :
    Pieces I g (-T) (fun x => γ (-x)) (-b) (-a) := by
  induction h with
  | single h => exact .single h.reverse
  | append _ _ h₁ h₂ => exact .append h₂ h₁

end Curvature.Causal
