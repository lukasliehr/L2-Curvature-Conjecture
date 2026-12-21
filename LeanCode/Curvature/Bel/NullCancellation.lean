import Curvature.Bel.NullCancellation.Axis

/-!
# Transverse null cancellation

Lemma 19.15 (`sc:bel:null-cancellation`). The observer frame in the
conclusion is arbitrary. Only the intermediate pressure estimate uses
a frame whose final vector is the given spatial unit vector.
-/

open Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel
open DivCurl NullCancellation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M} {p : M}
    {o : TimeOrientation I g} {w : Orientation ℝ (TangentSpace I p) Slot}
    {T N : TangentSpace I p} {b : Basis Slot ℝ (TangentSpace I p)}
    {F : Tensor (TangentSpace I p) 0 4}

theorem TFrame.null_cancellation (h : TFrame o w T b) (hg : IsLorentzian I g)
    (hF : letI := tangent_finite I p
          IsWeyl (hg.flat p) F)
    (hn : g p N N = 1) (ho : g p T N = 0) :
    letI := tangent_finite I p
    let C := transverse (entries b (Q (hg.flat p) w F)) (spatialCoords b N)
    let L := T + N
    blockNorm C ≤ hg.observerNorm h.future.2 F * hg.observerNorm h.future.2 (insertLast F L) ∧
    blockNorm C ≤ 4 * Real.sqrt 5 * hg.observerNorm h.future.2 F *
      hg.observerNorm h.future.2 (insertLast F L) := by
  letI := tangent_finite I p
  have hd : finrank ℝ E = 4 := (tangent_finrank (I := I) p).symm.trans
    ((finrank_eq_card_basis b).trans (Fintype.card_fin 4))
  obtain ⟨c,hc,hN⟩ := h.future.exists_frame_normal hg hd w hn ho
  have hf : Observer.LorentzFrame (hg.flat p).toLinearMap c 0 := hc.frame
  have ha := axis_bound hF hf hc.positive
  have he := (hc.energy_density hg hF).2
  rw [entries_leftDual hf hc.positive,(IsWeyl.entries hF hf).dual_blocks.1] at he
  have hq : Null.density c F (hg.flat p) w =
      1/4 * hg.observerNorm h.future.2 (insertLast F (T + N)) ^ 2 := by
    have hu := (hc.null_flux hg hF).2.1
    rw [Null.density,hc.head,Null.outgoing,hc.head,hN]
    rw [Null.outgoing,hc.head,hN] at hu
    linarith only [hu]
  rw [he,hq,hN,← transverse_norm hc hg,transverse_norm h hg] at ha
  have hp : 0 ≤ hg.observerNorm h.future.2 F := Real.sqrt_nonneg _
  have hr : 0 ≤ hg.observerNorm h.future.2 (insertLast F (T + N)) := Real.sqrt_nonneg _
  have hs : blockNorm (transverse (entries b (Q (hg.flat p) w F)) (spatialCoords b N)) ≤
      hg.observerNorm h.future.2 F * hg.observerNorm h.future.2 (insertLast F (T + N)) := by
    apply le_of_sq_le_sq _ (mul_nonneg hp hr)
    rw [mul_pow]
    linarith only [ha,mul_nonneg (sq_nonneg (hg.observerNorm h.future.2 F))
      (sq_nonneg (hg.observerNorm h.future.2 (insertLast F (T + N))))]
  have hk : 1 ≤ 4 * Real.sqrt 5 := by
    nlinarith only [Real.sqrt_nonneg 5,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  exact ⟨hs,hs.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp hk) hr)⟩

end Curvature.Bel
