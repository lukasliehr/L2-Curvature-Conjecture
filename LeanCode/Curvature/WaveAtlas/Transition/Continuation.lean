import Curvature.WaveAtlas.Calculus
import Curvature.WaveAtlas.Transition.Local

/-!
# Continuation through a closed cone

For `st:a15-collar:transition` use the supremum of the parameters
through which agreement holds. At its value use one-sided continuity
at each fixed spatial point, including points of the moving sphere.
No uniform lower bound for the successive time lengths is needed.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.WaveAtlas.Transition

open Einstein
open Sobolev (axis Domain)
open Registration
open Registration.Gauge (cap cone Clock Field)
local notation "Ω" => Einstein.NormalFlow.slab


theorem continuation {a : ℝ} (ha : 0 ≤ a) (P : ℝ → Prop)
    (close : ∀ q ∈ Icc 0 a, (∀ s ∈ Ico 0 q, P s) → P q)
    (advance : ∀ q ∈ Ico 0 a, P q → ∃ δ > 0, ∀ s ∈ Icc 0 a, q < s → s < q+δ → P s) :
    ∀ s ∈ Icc 0 a, P s := by
  let S := {t : ℝ | t ∈ Icc 0 a ∧ ∀ s ∈ Icc 0 t, P s}
  have h₀ : (0:ℝ) ∈ S := by
    refine ⟨left_mem_Icc.mpr ha,?_⟩
    intro s hs
    have he := le_antisymm hs.2 hs.1
    subst s
    exact close _ (left_mem_Icc.mpr ha) (fun u hu => (hu.2.not_ge hu.1).elim)
  have hb : ∀ t ∈ S, t ≤ a := fun _ h => h.1.2
  obtain ⟨hl,hu,hex⟩ := Calculus.supremum (S := S) ⟨_,h₀⟩ ⟨a,fun t ht => hb t ht⟩
  let q := sSup S
  have hq : q ∈ Icc 0 a := ⟨hl _ h₀,hu _ hb⟩
  have hj : ∀ s ∈ Ico 0 q, P s := by
    intro s hs
    obtain ⟨t,ht,hts⟩ := hex _ hs.2
    exact ht.2 s ⟨hs.1,hts.le⟩
  have hp := close q hq hj
  have hk : ∀ s ∈ Icc 0 q, P s := by
    intro s hs
    rcases hs.2.eq_or_lt with he|he
    · exact he.symm ▸ hp
    · exact hj _ ⟨hs.1,he⟩
  rcases hq.2.eq_or_lt with he|he
  · exact he ▸ hk
  obtain ⟨δ,hδ,hstep⟩ := advance q ⟨hq.1,he⟩ hp
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min he (lt_add_of_pos_right q hδ))
  have htS : t ∈ S := by
    refine ⟨⟨hq.1.trans ht.le,(lt_min_iff.mp ht').1.le⟩,fun s hs => ?_⟩
    rcases le_or_gt s q with h|h
    · exact hk _ ⟨hs.1,h⟩
    · exact hstep s ⟨hs.1,hs.2.trans (lt_min_iff.mp ht').1.le⟩ h
        (hs.2.trans_lt (lt_min_iff.mp ht').2)
  exact (ht.not_ge (hl t htS)).elim

structure Window (T d C D a : ℝ) (U : Set (Domain 3)) : Prop where
  openSet : IsOpen U
  contains : closedBall 0 d ⊆ U
  radius : 0 < d
  width : 0 < T
  speed : 0 < C
  margin : C < D
  positive : 0 < a
  short : a < min T (d/D)

namespace Window

variable {T d C D a : ℝ} {U : Set (Domain 3)} {g h : Field} (W : Window T d C D a U)

include W

theorem D_pos : 0 < D := W.speed.trans W.margin

theorem radius_pos {s : ℝ} (hs : s ≤ a) : 0 < d-D*s := by
  rw [sub_pos,mul_comm]
  exact (lt_div_iff₀ W.D_pos).mp (hs.trans_lt (lt_min_iff.mp W.short).2)

theorem subset {s : ℝ} (hs : s ∈ Icc 0 a) : cap (-s) (d-D*s) ⊆ Ω T U := by
  rw [Gauge.cap_image]
  rintro _ ⟨x,hx,rfl⟩
  rw [NormalFlow.point_mem]
  refine ⟨⟨neg_lt_neg (hs.2.trans_lt (lt_min_iff.mp W.short).1),
    (neg_nonpos.mpr hs.1).trans_lt W.width⟩,W.contains ?_⟩
  exact closedBall_subset_closedBall (sub_le_self _ (mul_nonneg W.D_pos.le hs.1)) hx

theorem initial : cap 0 d ⊆ Ω T U := by
  simpa using W.subset (left_mem_Icc.mpr W.positive.le)

theorem limit (hg : NormalMetric (Ω T U) g) (hh : NormalMetric (Ω T U) h)
    {q : ℝ} (hq : q ∈ Icc 0 a) (hprev : ∀ s ∈ Ico 0 q, Agrees g h (-s) (d-D*s))
    (h₀ : Agrees g h 0 d) : Agrees g h (-q) (d-D*q) := by
  rcases hq.1.eq_or_lt with hz|hz
  · rw [← hz,neg_zero,mul_zero,sub_zero]
    exact h₀
  intro z hz'
  rw [Gauge.cap_image] at hz'
  obtain ⟨x,hx,rfl⟩ := hz'
  let line (s : ℝ) := point (-s) x
  have hc : Continuous line := spacetime.continuous.comp (continuous_id.neg.prodMk continuous_const)
  have hb {s : ℝ} (hs : s ≤ q) : line s ∈ cap (-s) (d-D*s) :=
    Gauge.cap_point.mpr (closedBall_subset_closedBall
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hs W.D_pos.le) d) hx)
  have hm : MapsTo line (Icc 0 q) (Ω T U) :=
    fun _ hs => W.subset (s := _) ⟨hs.1,hs.2.trans hq.2⟩ (hb hs.2)
  have he : EqOn (first g ∘ line) (first h ∘ line) (Ico 0 q) := fun s hs =>
    hprev s hs (hb hs.2.le)
  have ho := slab_open T W.openSet
  exact he.of_subset_closure ((hg.first_continuous ho).comp hc.continuousOn hm)
    ((hh.first_continuous ho).comp hc.continuousOn hm) Ico_subset_Icc_self
    (closure_Ico hz.ne).symm.subset (right_mem_Icc.mpr hz.le)

theorem advance (hg : NormalMetric (Ω T U) g) (hh : NormalMetric (Ω T U) h)
    (hs : Speed (Ω T U) g C) (q : ℝ) (hq : q ∈ Ico 0 a)
    (he : Agrees g h (-q) (d-D*q)) :
    ∃ δ > 0, ∀ s ∈ Icc 0 a, q < s → s < q+δ → Agrees g h (-s) (d-D*s) := by
  have ho := slab_open T W.openSet
  have hc := W.subset (Ico_subset_Icc_self hq)
  obtain ⟨H,δ,K⟩ := gauge_uniqueness (W.radius_pos hq.2.le) W.speed W.margin
    (hg.datum ho hc) (hh.datum ho hc)
    (fun _ hx => congrArg Prod.fst (he hx)) (fun _ hx => congrArg Prod.snd (he hx))
    (fun _ hx => hs _ (hc hx))
  refine ⟨δ,K.positive,fun s hseg hq' hs' => ?_⟩
  have hr : d-D*q-D*(-q- -s) = d-D*s := by ring
  have hb : -s ∈ Ioo (-q-δ) (-q) := ⟨by linarith,by linarith⟩
  rw [← hr]
  exact closed_jet ho hg hh W.D_pos K hb (hr.symm ▸ W.radius_pos hseg.2)
    (hr.symm ▸ W.subset hseg)

theorem past (hg : NormalMetric (Ω T U) g) (hh : NormalMetric (Ω T U) h)
    (hv : EqOn g h (cap 0 d)) (hj : EqOn (jet g) (jet h) (cap 0 d))
    (hs : Speed (Ω T U) g C) : ∀ s ∈ Icc 0 a, Agrees g h (-s) (d-D*s) := by
  have h₀ : Agrees g h 0 d := fun _ hx => Prod.ext (hv hx) (hj hx)
  exact continuation W.positive.le (fun s => Agrees g h (-s) (d-D*s))
    (fun _ hq hp => W.limit hg hh hq hp h₀) (W.advance hg hh hs)

end Window
end Curvature.WaveAtlas.Transition
