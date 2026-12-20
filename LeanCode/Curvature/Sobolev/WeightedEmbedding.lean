import Curvature.Weighted.Spaces
import Curvature.Sobolev.RealEmbedding

/-!
# Cartesian Sobolev classes and the Fourier embedding

The unweighted norm used in the weighted calculus counts each multi-index
once. This comparison with the Fourier norm is uniform in the target
dimension and applies without a prior continuous representative.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Curvature.Weighted

open Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {f : X → E}

/-- Every whole-space Sobolev certificate supplies the corresponding real
Fourier class and the comparison of the two integer norms. -/
theorem MemSobolev.exists_realSpace (h : MemSobolev ⊤ m f) :
    ∃ u : Sobolev.Hs.realSpace (m : ℝ) 3 E,
      ⇑(Sobolev.Hs.realPhysical (Nat.cast_nonneg m) u) =ᵐ[volume] f ∧
      (unweightedNorm ⊤ m f).toReal ^ 2 ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ (4 : ℝ) ^ m * (unweightedNorm ⊤ m f).toReal ^ 2 := by
  classical
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hv : vol ⊤ = volume := by rw [vol, Opens.coe_top, Measure.restrict_univ]
  have hp (α : Index) (ha : α ∈ indices 3 m) : MemLp (derivative ⊤ α f) 2 := by
    rw [← hv]
    exact ⟨(h.1.derivative_local ⟨α,ha⟩).aestronglyMeasurable,
      unweightedNorm_finite_iff.mp h.2 ⟨α,ha⟩⟩
  have hf : MemLp f 2 := by simpa using hp 0 (mem_indices.mpr (by simp))
  let G := fun α : Index ↦ if hα : α ∈ indices 3 m then (hp α hα).toLp _ else 0
  have hg (α : Index) (ha : α ∈ indices 3 m) :
      HasWeakPartial ⊤ α (hf.toLp f) (G α) := by
    rw [show G α = (hp α ha).toLp _ from dif_pos ha]
    exact HasWeakDeriv.congr (h.1.weak ⟨α,ha⟩)
      (ae_restrict_of_ae hf.coeFn_toLp.symm) (ae_restrict_of_ae (hp α ha).coeFn_toLp.symm)
  obtain ⟨u,hu⟩ := (Sobolev.Hs.mem_real_integer_iff m (hf.toLp f)).mpr
    (fun α ha ↦ ⟨G α, hg α ha⟩)
  have he : (unweightedNorm ⊤ m f).toReal ^ 2 = ∑ α ∈ indices 3 m, ‖G α‖ ^ 2 := by
    rw [← ENNReal.toReal_pow, unweightedNorm_sq, unweightedSq, hv,
      ENNReal.toReal_sum (fun α _ ↦ ENNReal.pow_ne_top (hp α.val α.property).2.ne),
      ← Finset.sum_coe_sort (indices 3 m)]
    apply Finset.sum_congr rfl
    intro α _
    rw [ENNReal.toReal_pow, show G α.val = (hp α.val α.property).toLp _ from dif_pos α.property,
      Lp.norm_toLp]
  refine ⟨u, by rw [hu]; exact hf.coeFn_toLp, ?_⟩
  rw [he]
  have hb := Sobolev.Hs.real_integer_norm_bounds (u := u) (g := G) (fun α ha ↦ by
    rw [hu]
    exact hg α ha)
  norm_num only [Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num] at hb
  exact hb

/-- Dimension-independent target constant for the whole-space H² estimate. -/
def C₂ : ℝ≥0∞ := embeddingConstant 3 2 * 4

theorem C₂_lt_top : C₂ < ⊤ :=
  ENNReal.mul_lt_top ((embeddingConstant_lt_top_iff 3 2).mpr (by norm_num)) (by finiteness)

theorem MemSobolev.exists_continuous_two (h : MemSobolev ⊤ 2 f) :
    ∃ g : X → E, Continuous g ∧ g =ᵐ[volume] f ∧
      ∀ x, ‖g x‖ₑ ≤ C₂ * unweightedNorm ⊤ 2 f := by
  obtain ⟨u,hu,_,hb⟩ := h.exists_realSpace
  have ht : (↑(3 : ℕ) : ℝ) / 2 < (↑(2 : ℕ) : ℝ) := by norm_num
  have hn : ‖u‖ ≤ 4 * (unweightedNorm ⊤ 2 f).toReal := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact hb
  have he := ENNReal.ofReal_le_ofReal hn
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal h.2.ne] at he
  refine ⟨_, Sobolev.Hs.realRepresentative_continuous ht u,
    (Sobolev.Hs.realRepresentative_ae ht u _).trans hu, fun x ↦ ?_⟩
  obtain ⟨heq,hb'⟩ := Sobolev.Hs.realRepresentative_sup ht u
  rw [← heq, show embeddingConstant 3 (↑(2 : ℕ)) = embeddingConstant 3 2 by simp] at hb'
  rw [C₂, mul_assoc]
  exact (le_iSup (fun y ↦ ‖Sobolev.Hs.realRepresentative u y‖ₑ) x).trans
    (hb'.trans (mul_le_mul_right he _))

theorem MemSobolev.continuous_two_bound (h : MemSobolev ⊤ 2 f) (hc : Continuous f) (x : X) :
    ‖f x‖ₑ ≤ C₂ * unweightedNorm ⊤ 2 f := by
  obtain ⟨g,hg,he,hb⟩ := h.exists_continuous_two
  obtain rfl := (hg.ae_eq_iff_eq volume hc).mp he
  exact hb x

end Curvature.Weighted
