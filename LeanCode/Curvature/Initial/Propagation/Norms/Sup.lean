import Curvature.Initial.Propagation.Norms.Running

/-!
# Continuity of the essential supremum on increasing prefixes

At every positive threshold the decay assumption bounds the
exterior uniformly. Only the remaining fixed disk enters the
compact maximum argument.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Propagation.Norms
open Parabolic.Graph (Field Ambient Label Plane Φ slope weight labels labels_mem W W_pos)
open Continuity (times box region dV a rho Prefix box_mono)
open GraphTail (Decay chart box_measurable tail tail_pos tail_le tail_integrable)
variable {b t A : ℝ} {g k : Field} {f dt F : Label → ℝ}
    (hp : Prefix b f dt) (hd : Local.Prepared 1 g k)
    (hb : -1 ≤ b) (hs : ∀ w ∈ box b, ‖slope f w‖ ≤ 1)
    (hu : ∃ D : ℝ, ∀ w ∈ box b, dt w ≤ D) (hF : Decay b F A)

def highest (F : Label → ℝ) (s : ℝ) := ⨆ y : Plane, ‖F (s,y)‖ₑ

open Parabolic.Continuation.Weight

include hF in
theorem outside {d : ℝ≥0∞} (hd : 0 < d) (hd' : d ≠ ⊤) :
    ∃ R : ℝ, ∀ s ∈ times b, ∀ y : Plane, R ≤ ‖y‖ → ‖F (s,y)‖ₑ ≤ d := by
  have hh (y : Plane) : ‖y‖ * tail y ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (norm_le y) (tail_pos y).le).trans ?_
    unfold tail power
    rw [Real.rpow_neg (pos y).le,← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos (pos _) _)).mpr
      (Real.self_le_rpow_of_one_le (one_le _) (by norm_num))
  have hd₀ := ENNReal.toReal_pos hd.ne' hd'
  refine ⟨A/d.toReal,fun s hs y hy => ?_⟩
  rw [← ofReal_norm,Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal ((hF.bound (s,y) ⟨hs,trivial⟩).trans ?_)).trans_eq
    (ENNReal.ofReal_toReal hd')
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' hd₀).mp hy) (tail_pos y).le).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right hd₀.le (hh y)

include hF in
theorem compact_sup (R : ℝ) :
    ContinuousOn (fun s => ⨆ y ∈ closedBall (0:Plane) R, ‖F (s,y)‖ₑ) (times b) := by
  let L := closedBall (0:Plane) R
  let f (s : times b) (y : Plane) := ‖F (s.val,y)‖ₑ
  have hc : Continuous (Function.uncurry f) :=
    hF.cont.enorm.comp_continuous (f := fun z : times b × Plane => (z.1.val,z.2))
      (by fun_prop) fun z => ⟨z.1.property,trivial⟩
  rw [continuousOn_iff_continuous_restrict]
  refine ((isCompact_closedBall (0:Plane) R).continuous_sSup (f := f) hc).congr ?_
  intro s
  rw [sSup_image]
  rfl

include hF in
theorem highest_continuous : ContinuousOn (highest F) (times b) := by
  intro t ht
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨y,hy⟩ := lt_iSup_iff.mp hc
    have hh : ContinuousOn (fun s => ‖F (s,y)‖ₑ) (times b) :=
      hF.cont.enorm.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => ⟨hs,trivial⟩
    exact ((hh t ht).eventually (lt_mem_nhds hy)).mono
      fun s h => lt_of_lt_of_le h (le_iSup (fun x => ‖F (s,x)‖ₑ) y)
  · intro c hc
    obtain ⟨d,h₁,h₂⟩ := exists_between hc
    obtain ⟨R,hR⟩ := outside hF (bot_le.trans_lt h₁) (h₂.trans_le le_top).ne
    have h₃ : (⨆ y ∈ closedBall (0:Plane) R, ‖F (t,y)‖ₑ) < d :=
      lt_of_le_of_lt (iSup₂_le fun y _ => le_iSup (fun x => ‖F (t,x)‖ₑ) y) h₁
    filter_upwards [self_mem_nhdsWithin, (compact_sup hF R t ht).eventually
      (gt_mem_nhds h₃)] with s hs h
    refine lt_of_le_of_lt (iSup_le fun y => ?_) h₂
    rcases le_total R ‖y‖ with hy|hy
    · exact hR _ hs _ hy
    exact (le_iSup₂_of_le y (mem_closedBall_zero_iff.mpr hy) le_rfl).trans h.le

include hp hd in
theorem sup (_hb : -1 ≤ b) (_hs : ∀ w ∈ box b, ‖slope f w‖ ≤ 1)
    (_hu : ∃ D : ℝ, ∀ w ∈ box b, dt w ≤ D) (hF : Decay b F A) :
    ContinuousOn (fun t => Continuity.bulk t g f ⊤ F) (Icc (-1) b) := by
  refine ((running_continuous (highest_continuous hF)).mono
    (fun _ ht => sub_times ht)).congr ?_
  intro t ht
  have hr : Decay t F A :=
    ⟨hF.nonneg,hF.cont.mono (box_mono ht.2),fun w hw => hF.bound w (box_mono ht.2 hw)⟩
  change Continuity.bulk t g f ⊤ F = running t (highest F)
  rw [sup_eq (shorter hp (sub_times ht)) hd hr (by linarith [ht.1])]
  unfold running highest
  refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
  · rintro ⟨s,y⟩ hs
    exact le_iSup₂_of_le s hs.1 (le_iSup (fun x => ‖F (s,x)‖ₑ) y)
  · intro s hs
    exact iSup_le fun y => le_iSup₂_of_le (s,y) ⟨hs,trivial⟩ le_rfl

end Curvature.Initial.Propagation.Norms
