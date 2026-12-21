import Curvature.Initial.GraphExtension.Correction
import Curvature.Initial.GraphExtension.Agreement
import Curvature.Initial.GraphExtension.Flat

/-!
# The open graph image and phase equation

Lemma `st:fd067-1:graph-extension`. The open interval contains
both endpoints of the prescribed prefix. The phase equation
uses the trace of the projected ambient second form, including
the two boundary leaves.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GraphExtension

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope strip labels phase)
open Continuity (Incoming times box region Prefix)
open RicciCoordinates (form)
open Sobolev (axis)

variable {b c : ℝ} {S : WithTop ℝ} {g k : Field} {f dt : Label → ℝ}

def time (c : ℝ) (f : Label → ℝ) := phase 0 (Iio c) f

def Equation (c : ℝ) (g k : Field) (f : Label → ℝ) (x : Ambient) : Prop :=
  mean c g f x - form (k x) (normal c g f x) (normal c g f x) = 1 - lapse c g f x

structure Geometry (b c : ℝ) (g k : Field) (f dt : Label → ℝ) : Prop where
  chart : Chart g k b c (plus f)
  original : Prefix b f dt
  agreement : Agreement c g original
  isOpen : IsOpen (U c (plus f))
  bijective : BijOn (Φ (plus f)) (strip (Iio c)) (U c (plus f))
  forward : ContDiffOn ℝ ∞ (Φ (plus f)) (strip (Iio c))
  inverse : ContDiffOn ℝ ∞ (labels (Iio c) (plus f)) (U c (plus f))
  time_smooth : ContDiffOn ℝ ∞ (time c (plus f)) (U c (plus f))
  regular : ∀ x ∈ U c (plus f), fderiv ℝ (time c (plus f)) x ≠ 0
  inverse_time : ∀ w ∈ strip (Iio c), time c (plus f) (Φ (plus f) w) = w.1
  preimage : {x ∈ U c (plus f) | time c (plus f) x ∈ times b} = region b f
  lapse_eq : ∀ x ∈ U c (plus f),
    lapse c g (plus f) x = (Graph.gradientLength g (time c (plus f)) x)⁻¹
  normal_eq : ∀ x ∈ U c (plus f),
    normal c g (plus f) x = lapse c g (plus f) x • Graph.metricGradient g (time c (plus f)) x
  equation : ∀ x ∈ region b f, Equation c g k (plus f) x
  phase_equation : Graph.phaseEquation g k (Iio c) (plus f)
  flat : ∀ x : Ambient, Graph.vertical x < -2 → Flat c g k (plus f) x

namespace Chart

variable (h : Chart g k b c f)
include h

theorem inverse_time {w : Label} (hw : w ∈ strip (Iio c)) :
    time c f (Φ f w) = w.1 := by
  rw [time,h.rising.time.phase_apply h.rising.positive 0 hw,zero_add]

theorem preimage : {x ∈ U c f | time c f x ∈ times b} = region b f := by
  ext x
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,ht⟩
    rw [h.inverse_time hw] at ht
    exact ⟨w,⟨ht,trivial⟩,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨h.maps (h.subset hw),by rw [h.inverse_time (h.subset hw)]; exact hw.1⟩

theorem lapse_eq (x : Ambient) (hx : x ∈ U c f) :
    lapse c g f x = (Graph.gradientLength g (time c f) x)⁻¹ := by
  obtain ⟨w,hw,rfl⟩ := hx
  rw [h.lapse_value hw,time,← h.rising.lapse_length 0 h.prepared.positive hw,
    h.rising.lapse_value g hw]
  rfl

theorem normal_eq (x : Ambient) (hx : x ∈ U c f) :
    normal c g f x = lapse c g f x • Graph.metricGradient g (time c f) x := by
  obtain ⟨w,hw,rfl⟩ := hx
  have he := h.rising.normal_phase 0 h.prepared.positive hw
  rw [h.rising.lapse_value g hw] at he
  rw [h.normal_value hw,h.lapse_value hw]
  exact he.symm

theorem covariant (x v : Ambient) :
    covD c g f x v = Continuity.derivative g (normal c g f) x v := by
  have hd := Local.of_radius h.prepared.toData
  rw [covD,Continuity.derivative,Graph.connection_eq_christoffel hd.patch.metric₂
    hd.metric.contDiffOn (mem_univ x)]

end Chart

theorem geometry (u : Incoming g k S) (hd : Local.Prepared 1 g k)
    (hflat : ∀ t ∈ times (-1), ∀ y, u.solution.f (t,y) = t)
    (hb : b ∈ Icc (-1:ℝ) 2) (hbc : b < c) (hc : (c:WithTop ℝ) < S) :
    Geometry b c g k u.solution.f u.solution.dt := by
  have hh := chart u hd hflat hb.1 hbc hc
  have hS := (WithTop.coe_lt_coe.mpr hbc).trans hc
  have hp := Continuity.incoming_prefix u (show b ∈ Icc (-2:ℝ) 2 from
    ⟨by linarith [hb.1],hb.2⟩) hS
  have he : EqOn (speed (plus u.solution.f)) u.solution.dt (box b) :=
    fun z hz => extended_speed u hflat hd ⟨hz.1.1,(WithTop.coe_le_coe.mpr hz.1.2).trans_lt hS⟩ z.2
  have ha := hh.agreement hp he
  have hs := hh.rising
  refine ⟨hh,hp,ha,hh.open_U,(hs.time.injective hs.positive).bijOn_image,hs.smooth_Φ,
    hs.smooth_labels,hs.smooth_phase 0,fun _ hx => hs.phase_regular 0 hx,
    fun _ hw => hh.inverse_time hw,hh.preimage.trans region_eq,hh.lapse_eq,hh.normal_eq,?_,
    (hs.equivalent hd.toData).mp (equation u hflat hd hc),fun _ hx => hh.flat hx⟩
  rintro _ ⟨w,hw,rfl⟩
  rw [Equation,ha.mean w hw,ha.normal w hw,ha.lapse w hw]
  have hw' : w ∈ strip (Iio c) := hh.subset hw
  have H := (hs.pointwise hd.toData hw').mp (equation u hflat hd hc hw')
  rw [hs.lapse_value g hw',he hw] at H
  obtain ⟨t,y⟩ := w
  simpa only [Graph.curvatureDefect,Graph.mean,Graph.theta,Graph.nabla,Graph.metric,Graph.normal,
    Graph.weight,Graph.spatial,Continuity.a,Phi_at hw.1.1,slope_at hw.1.1] using H

end Curvature.Initial.GraphExtension
