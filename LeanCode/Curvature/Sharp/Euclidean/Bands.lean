import Curvature.Sharp.Resolution.Real

/-!
# The one-step enlargement for real lists

The neighboring sum equals one on the closed support, including
the two boundaries of each annulus and the low-frequency ball.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp.Euclidean

open Sobolev (L2Class Hs)

variable (C : Cutoff) {j : ℕ} {ξ : X}

theorem enlargement (j : ℕ) :
    (∀ ξ, wide C 1 j ξ ∈ Icc (0:ℝ) 1) ∧
    EqOn (wide C 1 j) (fun _ => 1) (tsupport (p C j)) ∧
    tsupport (wide C 1 j) ⊆ band 2 j :=
  ⟨wide_range C 1 j, fun _ h => wide_one C (p_support C j h), wide_support C 1 j⟩

theorem enlargement_zero : tsupport (wide C 1 0) ⊆ closedBall 0 4 := by
  simpa only [band_zero, show scale 2 = 4 by norm_num [scale]] using (enlargement C 0).2.2

theorem enlargement_pos (hj : 0 < j) (h : ξ ∈ tsupport (wide C 1 j)) :
    ‖ξ‖ ∈ Icc (scale j / 4) (scale (j+2)) ∧
    wide C 1 j ξ = wide C 1 1 ((2 / scale j) • ξ) := by
  refine ⟨?_,wide_pos C 1 hj ξ⟩
  have ha := (band_pos hj).mp ((enlargement C j).2.2 h)
  rw [scale_add,div_eq_inv_mul,mul_comm (scale j)]
  simpa only [show scale 2 = 4 by norm_num [scale]] using ha

theorem neighbors (h : ξ ∈ tsupport (p C j)) :
    ∑ k ∈ Finset.Icc (j-1) (j+1), p C k ξ = 1 := by
  let S := {η : X | ∑ k ∈ Finset.Icc (j-1) (j+1), p C k η = 1}
  have hc : IsClosed S :=
    isClosed_eq (continuous_finsetSum _ fun i _ => (p_smooth C i).continuous) continuous_const
  suffices hh : Function.support (p C j) ⊆ S from closure_minimal hh hc h
  intro η hη
  change p C j η ≠ 0 at hη
  change ∑ k ∈ Finset.Icc (j-1) (j+1), p C k η = 1
  have ha : ‖η‖ ≤ scale (j+1) := by rw [scale_succ]; exact (p_upper C hη).le
  rw [← low_one C ha, ← telescope]
  refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr ?_) ?_
  · have := (Finset.mem_Icc.mp hk).2
    omega
  · intro k hk hk'
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc] at hk'
    by_contra hn
    have := p_adjacent C hn hη (by omega)
    omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fixed points of the widened multiplier, a condition stronger than
mere support in the containing annulus. -/
def InBand (j : ℕ) (u : L2Class 2 E) : Prop := realWiden C 1 j u = u

theorem project_inBand (j : ℕ) (u : L2Class 2 E) : InBand C j (realProject C j u) := by
  apply Sobolev.embedL2_injective
  rw [embed_realWiden,embed_realProject,widen_project C le_rfl]

theorem block_inBand {s : ℝ} (j : ℕ) (u : Hs.realSpace s 2 E) : InBand C j (realBlock C j u) := by
  apply Sobolev.embedL2_injective
  rw [embed_realWiden,embed_realBlock,widen_block C le_rfl]

theorem InBand.localized {u : L2Class 2 E} (h : InBand C j u) : RealLocalized 2 j u := by
  rw [← show realWiden C 1 j u = u from h, RealLocalized, embed_realWiden]
  exact widen_localized C 1 j _

end Curvature.Sharp.Euclidean
