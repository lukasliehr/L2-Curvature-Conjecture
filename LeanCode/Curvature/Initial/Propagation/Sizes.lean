import Curvature.Initial.Propagation.Compare
import Curvature.Initial.Propagation.History
import Curvature.Initial.Propagation.Norms

/-!
# Continuity of the actual bootstrap quantities

A single open chart, chosen before truncating, supplies a common
majorant for the lengths. No lapse assumption is used in their
continuity or in passing from the essential supremum to a pointwise
bound at a time face.
-/

open Filter Metric Set MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Propagation
open Parabolic
open Parabolic.Graph (Field Label Ambient Φ speed slope)
open GraphExtension (U plus Phi_at)
open Continuity (times box Prefix box_mono gradA low high a bulk leafSup Incoming)
open GraphTail (Decay)

variable {b c t : ℝ} {S : WithTop ℝ} {g k : Field} {f dt : Label → ℝ}

theorem history_of_chart
    (p : Prefix b f dt) (h : GraphExtension.Chart g k b c (plus f))
    (he : EqOn (speed (plus f)) dt (box b)) (hs : ∀ w ∈ box b, ‖slope f w‖ ≤ 1) :
    Nonempty (History b g f dt) := by
  obtain ⟨A,hA⟩ := lapse_bound h he
  obtain ⟨_,hB⟩ := gradient_vanish h
  obtain ⟨_,hC⟩ := tangent_vanish h
  obtain ⟨_,hD⟩ := gauss_bound h
  obtain ⟨_,hE⟩ := derivative_vanish h
  have hu := speed_bound h he
  have hd := h.prepared
  have hb := h.lower
  refine ⟨⟨Usize c g f dt,Vsize c g f,?_,Norms.bulk p hd hb hs hu hE,
    fun _ ht => low_eq h he ht,fun _ ht => high_eq h ht,?_⟩⟩
  · exact ((((Norms.leaf p hd hb hs hu hA).add (Norms.leaf p hd hb hs hu hB)).add
      (Norms.sup p hd hb hs hu hA)).add (Norms.bulk p hd hb hs hu hC)).add
        (Norms.bulk p hd hb hs hu hD)
  · intro t ht w hw
    have hh : Decay t (fun w => a g f dt w - 1) A :=
      ⟨hA.nonneg,hA.cont.mono (box_mono ht.2),fun _ hz => hA.bound _ (box_mono ht.2 hz)⟩
    have ht' : t ∈ times b := ⟨by linarith [ht.1],ht.2⟩
    have ht'' : ∃ D : ℝ, ∀ w ∈ box t, dt w ≤ D :=
      ⟨hu.choose,fun _ hz => hu.choose_spec _ (box_mono ht.2 hz)⟩
    have hw' := Norms.pointwise (p.restrict ht') hd ht.1
      (fun _ hz => hs _ (box_mono ht.2 hz)) ht'' hh w hw
    unfold Usize
    exact hw'.trans (le_add_self.trans (le_self_add.trans le_self_add))

theorem history (u : Incoming g k S) (hd : Local.Prepared 1 g k)
    (hflat : ∀ t ∈ times (-1), ∀ y, u.solution.f (t,y) = t)
    (hb : b ∈ Icc (-1:ℝ) 2) (hs : (b:WithTop ℝ) < S) :
    Nonempty (History b g u.solution.f u.solution.dt) := by
  obtain ⟨c,hbc,hc⟩ := Local.Maximal.later hs
  have H := GraphExtension.geometry u hd hflat hb hbc hc
  exact history_of_chart H.original H.chart
    (fun z hz => GraphExtension.extended_speed u hflat hd
      ⟨hz.1.1,(WithTop.coe_le_coe.mpr hz.1.2).trans_lt hs⟩ z.2)
    (slope_bound u hs)

end Curvature.Initial.Propagation
