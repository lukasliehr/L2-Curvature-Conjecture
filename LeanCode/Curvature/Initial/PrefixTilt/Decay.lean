import Curvature.Initial.PrefixTilt.Basic

/-!
# Finiteness of the prefix size and the closed-slice suprema

For `st:PI-regx:forced-strip:tilt`, choose a positive extension
margin inside the actual time interval. The ambient lengths on
that one chart agree with the prescribed endpoint jets. The
ordinary trace supremum includes both leaves.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixTilt
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box bulk leafSup gradLength thetaLength tangentLength Prefix frame)
open SpatialBounds (thetaSize)
open GraphExtension (plus Phi_at)
open GraphExtension.Decay (Fast)
open Propagation (Vanishes Controlled shape shape_fast shape_smooth frame_smooth)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Local (rotate)

variable {b c ε C : ℝ} {g k : Field} {f dt : Label → ℝ} {F : Label → ℝ}

theorem extension {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
    (h : NormalizedPrefix C ε g k Q u b) :
    ∃ c : ℝ, b < c ∧ (c : WithTop ℝ) < S ∧
      GraphExtension.Chart (rotate Q g) (rotate Q k) b c (plus u.solution.f) ∧
      EqOn (speed (plus u.solution.f)) u.solution.dt (box b) := by
  obtain ⟨e,he,hc,hg,_⟩ := GraphExtension.rotated h.chart.orthogonal h.prepared
    u h.flat h.interval h.before
  refine ⟨b+e,lt_add_of_pos_right _ he,hc,hg.chart,?_⟩
  exact fun z hz => GraphExtension.extended_speed u h.flat hg.chart.prepared
    ⟨hz.1.1,(WithTop.coe_le_coe.mpr hz.1.2).trans_lt h.before⟩ z.2

theorem shape_vanish (h : GraphExtension.Chart g k b c f) :
    Vanishes b (fun w => Continuity.norm₂ (g (Φ f w)) (fun v z => shape c g f (Φ f w) v z)) := by
  let G := fun (i j : Fin 3) (x : Ambient) =>
    shape c g f x (frame (g x) i) (frame (g x) j)
  have he (i j : Fin 3) : Controlled b (G i j ∘ Φ f) := by
    refine Propagation.scalar h (((shape_smooth h).clm_apply (frame_smooth h i)).clm_apply
      (frame_smooth h j)) ?_
    have hf := ((shape_fast h).clm_apply (Fast.const (axis i))).clm_apply (Fast.const (axis j))
    rw [zero_apply,zero_apply] at hf
    refine h.flat_germ hf fun w _ hw => ?_
    simp [G,h.metric_one hw,Continuity.frame_one]
  have hi (i) : Controlled b (fun w => ∑ j, (G i j ∘ Φ f) w ^ 2) :=
    Controlled.sum (G := fun j w => (G i j ∘ Φ f) w ^ 2) fun j => (he i j).sq
  exact (Controlled.sum (G := fun i w => ∑ j, (G i j ∘ Φ f) w ^ 2) hi).root

variable (h : GraphExtension.Chart g k b c (plus f)) (m : GraphMeasures.Data b g f dt)
    (p : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))

include h

theorem theta_decay : Vanishes b (thetaSize p.cap g f dt) := by
  refine (shape_vanish h).congr ?_
  rintro ⟨s,y⟩ hw
  dsimp only
  rw [Phi_at hw.1.1,thetaSize]
  exact congrArg (Continuity.norm₂ _) (funext fun v => funext fun z =>
    (h.second_at p hw v z).symm.trans (Propagation.shape_eq h _ _ _).symm)

include he in
theorem grad_decay : Vanishes b (gradLength p.cap g f dt) := by
  refine (Propagation.gradient_vanish h).congr ?_
  rintro ⟨s,y⟩ hw
  rw [Function.comp_apply,Phi_at hw.1.1,Propagation.grad_length h p (by linarith [h.lower])
    le_rfl he hw]

include he in
theorem tangent_decay : Vanishes b (tangentLength p.cap g f dt) := by
  refine (Propagation.tangent_vanish h).congr ?_
  rintro ⟨s,y⟩ hw
  rw [Function.comp_apply,Phi_at hw.1.1,Propagation.tangent_length h p (by linarith [h.lower])
    le_rfl he hw]

theorem derivative_decay : Vanishes b (thetaLength p.cap g f dt) := by
  refine (Propagation.derivative_vanish h).congr ?_
  rintro ⟨s,y⟩ hw
  rw [Function.comp_apply,Phi_at hw.1.1,Propagation.derivative_length h p (by linarith [h.lower])
    le_rfl h.lower hw]

include m

include p in
theorem bulk_finite (hf : Vanishes b F) {q : ℝ} (hq : 1 ≤ q) :
    bulk b g f (ENNReal.ofReal q) F < ⊤ := by
  obtain ⟨A,hA⟩ := hf
  rw [Propagation.Norms.transfer p h.prepared hA]
  exact (hA.volume_bound m.rho_continuous (fun w hw => (m.rho_bounds w hw).2)
    m.a_continuous m.lapse hq m.upper).trans_lt ENNReal.ofReal_lt_top

theorem theta_trace {q : ℝ} (hq : 1 ≤ q) :
    Trace b g f (thetaSize p.cap g f dt) (ENNReal.ofReal q) := by
  obtain ⟨A,hA⟩ := theta_decay h p
  have hr := hA.trace_continuous m.rho_continuous (fun w hw => (m.rho_bounds w hw).2) hq
  exact ⟨hr,GraphTail.time_essSup m.span hr,(hA.leaf_sup_bound m.rho_continuous
    (fun w hw => (m.rho_bounds w hw).2) hq).trans_lt ENNReal.ofReal_lt_top⟩

include he in
theorem finite (ε : ℝ) : T b p.cap ε g f dt < ⊤ := by
  have h₂ {F : Label → ℝ} (hv : Vanishes b F) : bulk b g f 2 F < ⊤ := by
    simpa using bulk_finite h m p hv (by norm_num : (1:ℝ) ≤ 2)
  have h₄ {F : Label → ℝ} (hv : Vanishes b F) : bulk b g f 4 F < ⊤ := by
    simpa using bulk_finite h m p hv (by norm_num : (1:ℝ) ≤ 4)
  have h₁ := h₂ (theta_decay h p)
  have h₂' := h₂ (grad_decay h p he)
  have h₃ := h₂ (derivative_decay h p)
  have h₄' := h₂ (tangent_decay h p he)
  have h₅ := h₄ (theta_decay h p)
  have h₆ := h₄ (grad_decay h p he)
  unfold T
  finiteness

end Curvature.Initial.PrefixTilt
