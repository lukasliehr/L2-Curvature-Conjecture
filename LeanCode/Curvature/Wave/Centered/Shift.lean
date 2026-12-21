import Curvature.Wave.Centered.Basic

/-!
# Translating and reversing compact perturbations

All bounds include the order-zero term. Local constancy in the
spatial exterior gives vanishing of every positive-order mixed
derivative there, even at a time face.

See `st:einstein-b:local-linear`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ}
open Sobolev Metric

theorem bounded_of_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} {r : ℝ} (hT : 0 < T) (hf : ContDiffOn ℝ ∞ f (slab T))
    (hc : ∃ c : E, ∀ p ∈ slab T, r ≤ ‖p.2‖ → f p = c) : BoundedMixed T f := by
  obtain ⟨c,hc⟩ := hc
  intro γ
  have he : ∃ b : E, ∀ p ∈ slab T, r < ‖p.2‖ → mixedPartial T γ f p = b := by
    induction γ using Mixed.index_induction with
    | base => exact ⟨c,fun p hp hx => by rw [mixedPartial_zero]; exact hc p hp hx.le⟩
    | step β i ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨0,fun p hp hx => ?_⟩
      have hl : mixedPartial T β f =ᶠ[𝓝[slab T] p] fun _ => b := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds
            ((continuous_snd.norm.continuousAt (x := p)).preimage_mem_nhds (lt_mem_nhds hx))]
          with z hz h using hb z hz h
      rw [mixedPartial_step hT hf β i hp,hl.fderivWithin_eq (hb p hp hx)]
      simp
  obtain ⟨b,hb⟩ := he
  have hs : Icc 0 T ×ˢ closedBall (0 : Eucl d) r ⊆ slab T := fun _ h => h.1
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    ((smooth_mixedPartial hT hf γ).continuousOn.mono hs)
  refine ⟨max C ‖b‖,fun p hp => ?_⟩
  rcases le_or_gt ‖p.2‖ r with hl|hl
  · exact (hC p ⟨hp,by simpa using hl⟩).trans (le_max_left _ _)
  · rw [hb p hp hl]
    exact le_max_right _ _

namespace System

def shift (S : System d q) (T : ℝ) : System d q where
  A₀ p := S.A₀ (p.1-T,p.2)
  A j p := S.A j (p.1-T,p.2)
  B p := S.B (p.1-T,p.2)

def backward (S : System d q) : System d q where
  A₀ p := S.A₀ (-p.1,p.2)
  A j p := -S.A j (-p.1,p.2)
  B p := -S.B (-p.1,p.2)

end System

namespace Centered

variable {r L : ℝ} (h : Centered S T lam Λ r)
include h

theorem shift (hl : 0 < L) (hu : L ≤ 2*T) :
    (S.shift T).Bounded L lam Λ := by
  let e := fun p : Point d => (p.1-T,p.2)
  have he : ContDiff ℝ ∞ e := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hm : MapsTo e (slab L) (centeredSlab T) := by
    rintro ⟨t,x⟩ ⟨hl',hu'⟩
    refine ⟨⟨?_,?_⟩,trivial⟩ <;> dsimp [e] at * <;> linarith
  have a₀ := h.A₀_smooth.comp he.contDiffOn hm
  have a (j) := (h.A_smooth j).comp he.contDiffOn hm
  have b := h.B_smooth.comp he.contDiffOn hm
  refine ⟨hl,h.positive,h.order,a₀,a,b,bounded_of_constant (r := r) hl a₀ ?_,
    fun j => bounded_of_constant (r := r) hl (a j) ?_,bounded_of_constant (r := r) hl b ?_,
    fun _ hp => h.A₀_sym _ (hm hp),fun j _ hp => h.A_sym j _ (hm hp),
    fun _ hp => h.coercive _ (hm hp)⟩
  · obtain ⟨c,hc⟩ := h.A₀_const
    exact ⟨c,fun p hp => hc (e p) (hm hp)⟩
  · obtain ⟨c,hc⟩ := h.A_const j
    exact ⟨c,fun p hp => hc (e p) (hm hp)⟩
  · obtain ⟨c,hc⟩ := h.B_const
    exact ⟨c,fun p hp => hc (e p) (hm hp)⟩

theorem backward : S.backward.Bounded T lam Λ := by
  let e := fun p : Point d => (-p.1,p.2)
  have he : ContDiff ℝ ∞ e := contDiff_fst.neg.prodMk contDiff_snd
  have hm : MapsTo e (slab T) (centeredSlab T) := by
    rintro ⟨t,x⟩ ⟨hl,hu⟩
    exact ⟨⟨neg_le_neg hu,(neg_nonpos.mpr hl).trans h.time.le⟩,trivial⟩
  have a₀ := h.A₀_smooth.comp he.contDiffOn hm
  have a (j) := ((h.A_smooth j).comp he.contDiffOn hm).neg
  have b := (h.B_smooth.comp he.contDiffOn hm).neg
  refine ⟨h.time,h.positive,h.order,a₀,a,b,bounded_of_constant (r := r) h.time a₀ ?_,
    fun j => bounded_of_constant (r := r) h.time (a j) ?_,bounded_of_constant (r := r) h.time b ?_,
    fun _ hp => h.A₀_sym _ (hm hp),fun j p hp => by
      apply LinearMap.IsSymmetric.isSelfAdjoint
      intro u v
      change ⟪-(S.A j (e p) u),v⟫ = ⟪u,-(S.A j (e p) v)⟫
      rw [inner_neg_left,inner_neg_right]
      exact congrArg Neg.neg ((h.A_sym j _ (hm hp)).isSymmetric u v),
    fun _ hp => h.coercive _ (hm hp)⟩
  · obtain ⟨c,hc⟩ := h.A₀_const
    exact ⟨c,fun p hp => hc (e p) (hm hp)⟩
  · obtain ⟨c,hc⟩ := h.A_const j
    exact ⟨-c,fun p hp hr => congrArg Neg.neg (hc (e p) (hm hp) hr)⟩
  · obtain ⟨c,hc⟩ := h.B_const
    exact ⟨-c,fun p hp hr => congrArg Neg.neg (hc (e p) (hm hp) hr)⟩

end Centered
end Curvature.Wave
