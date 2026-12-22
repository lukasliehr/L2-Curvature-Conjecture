import Curvature.Initial.NormalPacket.Basic

/-!
# Affine input at zero size

Use the height of the chosen maximal solution, including on the
parent interval used for derivatives. No identity outside that
interval is required of its representative.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.NormalPacket
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup Matrix3)
open Local (rotate)
open Continuity (times box Incoming Prepared)
open Sobolev (axis)
open SelectedStrip (Preparation)
open Continuity (Na area leafSup incoming_prefix)
open NormalLapseEstimate (Nq L)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

open BranchEnergy (level mixed top)
open ForcedStrip.Norms (size)
open PlanarMultipliers (Core core_rep)
open ForcedStrip.Measurable (testMap)

theorem level_zero {v : Label → ℝ} {s : ℝ} (hv : ∀ y, v (s,y) = 0) (b : ℝ) :
    level b (Function.curry v) s = 0 := by
  have he : BranchEnergy.lift (Function.curry v) s = ⇑(0 : Core) := by
    funext y
    simp [BranchEnergy.lift,BranchEnergy.embed,hv]
  rw [level,he,(core_rep b 0).size_eq,map_zero,enorm_zero]

theorem mixed_zero {v : Label → ℝ} (hv : ∀ s ∈ times 2, ∀ y, v (s,y) = 0) (b : ℝ) :
    mixed 2 b (Function.curry v) = 0 := by
  have he : level b (Function.curry v) =ᵐ[PlanarHeat.measure 2] 0 :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs => level_zero (hv s hs) b
  rw [mixed,eLpNorm_congr_ae he,eLpNorm_zero]

theorem essential_zero (g : Field) (f : Label → ℝ) {v : Label → ℝ}
    (hv : ∀ s ∈ times 2, ∀ y, v (s,y) = 0) (q : ℝ≥0∞) :
    essential g f q v = 0 :=
  le_zero_iff.mp ((essential_le ..).trans_eq
    (Continuity.leafSup_zero q fun z hz => hv z.1 hz.1 z.2))

theorem flat {f dt : Label → ℝ} (h : Continuity.Prefix 2 f dt)
    (hf : ∀ t, -2 ≤ t → ∀ y, f (t,y) = t) (C : ℝ) :
    Result h.cap Strip.Flat.I f dt C 0 := by
  have ht (w : Label) (hw : w ∈ box h.cap) : dt w = 1 := by
    have hh := h.deriv w.1 hw.1 w.2
    have hi : HasDerivWithinAt (fun t => f (t,w.2)) 1 (times h.cap) w.1 :=
      (hasDerivAt_id' w.1).hasDerivWithinAt.congr_of_mem (fun t h => hf t h.1 w.2) hw.1
    exact (uniqueDiffOn_Icc h.cap_pos w.1 hw.1).eq_deriv _ hh hi
  have ha : EqOn (Continuity.a Strip.Flat.I f dt) (fun _ => 1) (box h.cap) := by
    intro w hw
    have hs : slope f w = slope (Prod.fst : Label → ℝ) w :=
      Local.Maximal.slice_slope (t := w.1) (hf w.1 hw.1.1) w.2
    have he : Φ f w = Φ (Prod.fst : Label → ℝ) w :=
      congrArg (Parabolic.Graph.point w.2) (hf w.1 hw.1.1 w.2)
    rw [Continuity.a,ht w hw,Parabolic.Graph.weight,hs,he]
    exact Strip.Flat.lapse_one w
  have hq : EqOn (Na h.cap Strip.Flat.I f dt) (fun _ => 0) (box h.cap) := by
    intro w hw
    rw [Na,Continuity.cartesian,fderivWithin_congr ha (ha hw),fderivWithin_const_apply,
      _root_.zero_apply]
  have hq' (t) (hs : t ∈ times 2) (y) : Na h.cap Strip.Flat.I f dt (t,y) = 0 :=
    hq (Continuity.box_mono h.le_cap ⟨hs,trivial⟩)
  have hn (t) (hs : t ∈ times 2) (y) : Nq h.cap Strip.Flat.I f dt (t,y) = 0 := by
    rw [Nq,Continuity.cartesian,fderivWithin_congr hq (hq' t hs y),
      fderivWithin_const_apply,_root_.zero_apply]
  have htop : top 2 (1/2) (Function.curry (Na h.cap Strip.Flat.I f dt)) = 0 :=
    le_zero_iff.mp (iSup₂_le fun t hs => (level_zero (hq' t hs) _).le)
  refine ⟨?_,fun t hs => ?_⟩
  · rw [total,htop,mixed_zero hq',mixed_zero hn,essential_zero _ _ hq',
      essential_zero _ _ hq']
    simp
  rw [funext (hn t hs)]
  exact MemLp.zero

theorem zero {P : Preparation p} {D : CutoffInput p} (U : Member P D)
    (hz : D.d.η.toReal = 0) (C : ℝ) : Statement P D U C := by
  intro Q hQ
  let v := U.member Q hQ
  have he := v.zero hz
  have hf (t) (ht : -2 ≤ t) (y) : v.graph.solution.f (t,y) = t :=
    he.2 t ⟨ht,by rw [he.1]; exact WithTop.coe_lt_top _⟩ y
  have hp := incoming_prefix v.graph (right_mem_Icc.mpr (by norm_num : (-2:ℝ) ≤ 2)) v.later
  have hg := congrArg (rotate Q) (U.zero hz).1
  rw [Strip.Flat.rotate_I hQ] at hg
  conv => arg 6; rw [hz]
  conv => arg 2; rw [hg]
  exact flat hp hf C

end Curvature.Initial.NormalPacket
