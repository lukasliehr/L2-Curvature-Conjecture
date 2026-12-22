import Curvature.Initial.HeatRecovery.Laplacian
import Curvature.Initial.StripParabolic
import Curvature.Initial.LapseRecovery.Slice

/-!
# The lapse deviation as a parabolic test scalar

For `st:fd067-2:heat-q`, all finite words of the extended
deviation have the required weight-two bound. Restrict its
actual jets to the closed prefix. At either endpoint the normal
derivative on this strip is the given derivative on the longer
interval supplied by the maximal solution.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}

open MeasurableScale (Data Word jet)
open GraphExtension.Decay (Fast)
open Sobolev (directional)
open Continuity (a Na)

def deviation (g : Field) (f dt : Label → ℝ) (w : Label) := a g f dt w - 1

theorem data_of_fast {V : Set Label} {p : Label → ℝ} (hb : -2 < b) (hu : b ≤ 2)
    (ho : IsOpen V) (hs : box b ⊆ V) (hp : ContDiffOn ℝ ∞ p V) (hf : Fast b p 0) :
    Data b p := by
  have he (l : Word) : EqOn (jet b p l) (directional (l.map MeasurableScale.direction) p)
      (box b) := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons i l ih =>
      intro w hw
      have hd := Sobolev.directional_contDiffOn (vs := l.map MeasurableScale.direction) ho
        (hp.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl
          (1+(l.map MeasurableScale.direction).length))) (k := 1) le_rfl
      have hd' := (hd.contDiffAt (ho.mem_nhds (hs hw))).differentiableAt (by norm_num)
      simp only [MeasurableScale.jet,List.map_cons,directional]
      rw [fderivWithin_congr ih (ih hw),hd'.fderivWithin (Continuity.box_unique hb w hw)]
  have hav (l : List Label) : Fast b (directional l p) 0 := by
    induction l with
    | nil => exact hf
    | cons i l ih => exact ih.deriv i
  refine ⟨hb,hu,hp.mono hs,fun l => ?_⟩
  let L := l.map MeasurableScale.direction
  have hc : ContinuousOn (directional L p) (box b) :=
    ((Sobolev.directional_contDiffOn ho (vs := L) (k := 0)
      (hp.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (0+L.length))) le_rfl).continuousOn.mono hs)
  obtain ⟨A,hA,h⟩ := (hav L).base.global hc 2
  refine ⟨A,hA,fun w hw => ?_⟩
  rw [he l hw]
  simpa only [Nat.cast_ofNat] using h w hw

variable (h : GraphExtension.Chart g k b c (plus f))
    (p : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))

include h he p in
theorem data : Data b (deviation g f dt) := by
  let V := GraphExtension.lapse c g (plus f) ∘ Φ (plus f)
  have hc : ContDiffOn ℝ ∞ V (Graph.strip (Iio c)) :=
    h.smooth_lapse.comp h.rising.smooth_Φ h.maps
  have hv := h.lapse_fast.sub (Fast.const (1:ℝ))
  rw [sub_self] at hv
  refine StripParabolic.equivalent
    (data_of_fast (by linarith [h.lower]) p.upper h.rising.open_strip h.subset
      (hc.sub (contDiffOn_const (c := (1:ℝ)))) hv) ?_
  rintro ⟨s,y⟩ hw
  change _ = V (s,y) - 1
  unfold V deviation
  rw [Function.comp_apply,GraphExtension.Phi_at hw.1.1,h.lapse_at he hw]

include h p in
theorem normal (hw : w ∈ box b) :
    StripParabolic.N b g f dt (deviation g f dt) w = Na p.cap g f dt w := by
  have hm := Continuity.box_mono p.le_cap hw
  have hd := ((p.smooth_a h.prepared.metric h.prepared.positive).differentiableOn
    (by simp) _ hm).hasFDerivWithinAt
  have he' := (hd.mono (Continuity.box_mono p.le_cap)).fderivWithin
    (Continuity.box_unique (by linarith [h.lower] : -2 < b) w hw)
  unfold StripParabolic.N deviation Na Continuity.cartesian
  rw [fderivWithin_sub_const,he']

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H

theorem lapse_data : Data b (deviation g' f' dt') := by
  obtain ⟨_,_,_,hc,he⟩ := PrefixTilt.extension H.toNormalizedPrefix
  exact data hc H.prefix he

theorem initial (y : Plane) : deviation g' f' dt' (-2,y) = 0 := by
  have hc := Continuity.Flat.collar u H.rotated.local_data
    ((WithTop.coe_le_coe.mpr H.interval.1).trans_lt H.before)
  exact sub_eq_zero.mpr (hc.unit_lapse (show ((-2:ℝ),y) ∈ box (-1) from
    ⟨by norm_num [times],trivial⟩))

end Curvature.Initial.HeatRecovery
