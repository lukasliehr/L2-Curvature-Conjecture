import Curvature.Hilbert.Inverse
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smooth graph of the local zero set

`st:xb-007:implicit-graph`. A separate argument at each point avoids
choosing a neighbourhood of uniform differentiability at every order.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Hilbert

variable {Y X Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {D : Set Y} {W : Set X} {F : Y × X → Z}

omit [CompleteSpace Y] [CompleteSpace Z] [NormedSpace ℝ Y] in
theorem invertible_near {A : Y → X →L[ℝ] Z} {d : Y}
    (hc : ContinuousAt A d) (hi : (A d).IsInvertible) :
    ∀ᶠ t in 𝓝 d, (A t).IsInvertible := by
  obtain ⟨e, he⟩ := hi
  have hn : ContinuousAt
      (fun t => ‖e.symm.toContinuousLinearMap.comp (A t - e.toContinuousLinearMap)‖) d :=
    (continuousAt_const.clm_comp (hc.sub continuousAt_const)).norm
  have hz : ‖e.symm.toContinuousLinearMap.comp (A d - e.toContinuousLinearMap)‖ < 1 := by
    simp [he]
  filter_upwards [hn.eventually_lt continuousAt_const hz] with t ht
  obtain ⟨a, ha, _⟩ := local_inverse e (A t) ht
  exact ⟨a, ha⟩

theorem implicit_graph (hD : IsOpen D) (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ F (D ×ˢ W)) {d : Y} {u : X} (hd : d ∈ D) (hu : u ∈ W)
    (hz : F (d, u) = 0)
    (hi : ((fderiv ℝ F (d, u)).comp (ContinuousLinearMap.inr ℝ Y X)).IsInvertible) :
    ∃ (D₀ : Set Y) (W₀ : Set X) (s : Y → X),
      IsOpen D₀ ∧ d ∈ D₀ ∧ D₀ ⊆ D ∧ IsOpen W₀ ∧ u ∈ W₀ ∧ W₀ ⊆ W ∧
      MapsTo s D₀ W₀ ∧ ContDiffOn ℝ ∞ s D₀ ∧ s d = u ∧
      ∀ a ∈ D₀, ∀ b ∈ W₀, F (a, b) = 0 ↔ b = s a := by
  let A (p : Y × X) := (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ Y X)
  have ho := hD.prod hW
  have hm := ho.mem_nhds (show (d, u) ∈ D ×ˢ W from ⟨hd, hu⟩)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have ha : ContinuousAt A (d, u) :=
    ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt hm).clm_comp continuousAt_const
  have h := hf.contDiffAt hm
  let s := h.implicitFunction hn hi
  have hs : s d = u := h.implicitFunction_apply_self hn hi
  have hp : ∀ᶠ p in 𝓝 (d, u), p ∈ D ×ˢ W ∧ (A p).IsInvertible ∧
      (F p = 0 ↔ p.2 = s p.1) := by
    filter_upwards [hm, invertible_near ha hi,
      h.eventually_apply_eq_iff_implicitFunction hn hi] with t ht ht' he
    exact ⟨ht, ht', by rw [← hz, he]; exact eq_comm⟩
  obtain ⟨U, V, hU, hdu, hV, huv, hp'⟩ := mem_nhds_prod_iff'.mp hp
  have hv : s ⁻¹' V ∈ 𝓝 d := (h.contDiffAt_implicitFunction hn hi).continuousAt
    (hV.mem_nhds (show s d ∈ V from hs.symm ▸ huv))
  obtain ⟨D₀, hsub, hD₀, hd₀⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hdu) hv)
  have he (a) (ha : a ∈ D₀) (b) (hb : b ∈ V) :
      (a, b) ∈ D ×ˢ W ∧ (A (a, b)).IsInvertible ∧ (F (a, b) = 0 ↔ b = s a) :=
    hp' (show (a,b) ∈ U ×ˢ V from ⟨(hsub ha).1, hb⟩)
  refine ⟨D₀, V, s, hD₀, hd₀, fun a ha => (he a ha u huv).1.1, hV, huv,
    fun b hb => (he d hd₀ b hb).1.2, fun _ ha => (hsub ha).2, ?_, hs,
    fun a ha b hb => (he a ha b hb).2.2⟩
  intro a ha'
  have hv' : s a ∈ V := (hsub ha').2
  obtain ⟨hm', hi', hz'⟩ := he a ha' (s a) hv'
  have ha₁ := hf.contDiffAt (ho.mem_nhds hm')
  let g := ha₁.implicitFunction hn hi'
  have hga : g a = s a := ha₁.implicitFunction_apply_self hn hi'
  have hc : ContDiffAt ℝ ∞ g a := ha₁.contDiffAt_implicitFunction hn hi'
  apply ContDiffAt.contDiffWithinAt (hc.congr_of_eventuallyEq _)
  have hgv : g ⁻¹' V ∈ 𝓝 a := hc.continuousAt (hV.mem_nhds (hga.symm ▸ hv'))
  filter_upwards [hD₀.mem_nhds ha', hgv,
    ha₁.eventually_apply_implicitFunction hn hi'] with t ht htv het
  exact ((he t ht (g t) htv).2.2.mp (het.trans (hz'.mpr rfl))).symm

end Curvature.Hilbert
