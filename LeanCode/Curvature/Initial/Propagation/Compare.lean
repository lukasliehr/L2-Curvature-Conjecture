import Curvature.Initial.Propagation.Lengths
import Curvature.Initial.Propagation.Pullback

/-!
# One set of five lengths for every prefix

The three derivative lengths are chosen in the open extension once.
Their agreements below include every slice of each smaller strip.
Only a positive span, not a uniform speed bound, is needed for
uniqueness of the differential on the closed interval.
-/

open Filter Metric Set MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Propagation
open Parabolic
open Parabolic.Graph (Field Label Ambient Φ speed)
open GraphExtension (U plus Phi_at)
open Continuity (times box Prefix box_mono gradA low high a bulk leafSup)

variable {b c t : ℝ} {g k : Field} {f dt F G : Label → ℝ}

theorem Vanishes.congr (h : Vanishes b F) (he : EqOn G F (box b)) : Vanishes b G := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,hA.nonneg,hA.cont.congr he,fun w hw => (congrArg (|·|) (he hw)).trans_le
    (hA.bound w hw)⟩

theorem leaf_congr (g : Field) (f : Label → ℝ) (he : EqOn F G (box t)) :
    leafSup t g f 2 F = leafSup t g f 2 G :=
  iSup_congr fun s => iSup_congr fun hs => by
    rw [show (fun y => F (s,y)) = fun y => G (s,y) from
      funext fun _ => he ⟨hs,trivial⟩]

theorem bulk_congr (g : Field) (p : Prefix t f dt) (he : EqOn F G (box t)) :
    bulk t g f 2 F = bulk t g f 2 G := by
  refine eLpNorm_congr_ae ?_
  exact (ae_restrict_mem p.closed_region.measurableSet).mono fun _ hx =>
    he (Graph.labels_mem hx)

def Usize (c : ℝ) (g : Field) (f dt : Label → ℝ) (t : ℝ) :=
  leafSup t g f 2 (fun w => a g f dt w - 1) +
  leafSup t g f 2 (gradientSize c g (plus f) ∘ Φ (plus f)) +
  bulk t g f ⊤ (fun w => a g f dt w - 1) +
  bulk t g f 2 (tangentSize c g (plus f) ∘ Φ (plus f)) +
  bulk t g f 2 (Continuity.gauss g f)

def Vsize (c : ℝ) (g : Field) (f : Label → ℝ) (t : ℝ) :=
  bulk t g f 2 (derivativeSize c g (plus f) ∘ Φ (plus f))

variable (h : GraphExtension.Chart g k b c (plus f))
    (he : EqOn (speed (plus f)) dt (box b))
include h

include he in
theorem speed_bound : ∃ D : ℝ, ∀ w ∈ box b, dt w ≤ D := by
  have hc := (h.rising.smooth_speed.continuousOn.mono h.subset).sub
    (continuousOn_const (c := (1:ℝ)))
  have hh := h.speed_fast.sub (GraphExtension.Decay.Fast.const 1)
  rw [sub_self] at hh
  obtain ⟨C,_,hb⟩ := hh.base.global hc 0
  refine ⟨C+1,fun w hw => ?_⟩
  have ht := hb w hw
  simp only [Continuation.Weight.power,Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one,
    Real.norm_eq_abs] at ht
  rw [← he hw]
  exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) ht)

include he in
theorem lapse_bound : Vanishes b (fun w => a g f dt w - 1) := by
  refine (lapse_vanish h).congr ?_
  rintro ⟨s,y⟩ hw
  dsimp only
  rw [Phi_at hw.1.1,h.lapse_at he hw]

theorem gauss_bound : Vanishes b (Continuity.gauss g f) := by
  refine (gauss_vanish h).congr ?_
  rintro ⟨s,y⟩ hw
  rw [Function.comp_apply,Phi_at hw.1.1,h.gauss_at hw]

include he in
theorem low_eq (ht : t ∈ Icc (-1) b) (p : Prefix t f dt) :
    Usize c g f dt t = low t p.cap g f dt := by
  have ht' : -2 < t := by linarith [ht.1]
  have hg : EqOn (gradientSize c g (plus f) ∘ Φ (plus f))
      (Continuity.gradLength p.cap g f dt) (box t) := by
    rintro ⟨s,y⟩ hw
    rw [Function.comp_apply,Phi_at hw.1.1,grad_length h p ht' ht.2 he hw]
  have ha : EqOn (tangentSize c g (plus f) ∘ Φ (plus f))
      (Continuity.tangentLength p.cap g f dt) (box t) := by
    rintro ⟨s,y⟩ hw
    rw [Function.comp_apply,Phi_at hw.1.1,tangent_length h p ht' ht.2 he hw]
  rw [Usize,leaf_congr g f hg,bulk_congr g p ha]
  rfl

theorem high_eq (ht : t ∈ Icc (-1) b) (p : Prefix t f dt) :
    Vsize c g f t = high t p.cap g f dt := by
  have ht' : -2 < t := by linarith [ht.1]
  refine bulk_congr g p ?_
  rintro ⟨s,y⟩ hw
  rw [Function.comp_apply,Phi_at hw.1.1,derivative_length h p ht' ht.2 ht.1 hw]

end Curvature.Initial.Propagation
