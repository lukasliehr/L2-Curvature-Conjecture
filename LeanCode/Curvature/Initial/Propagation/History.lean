import Curvature.Initial.Improvement
import Curvature.Initial.Continuity.Flat.Bootstrap

/-!
# Propagating the two strict gains on a truncated interval

The two nonnegative extended sizes need no quotient or real-valued
representative. Their simultaneous closed sublevel set is open by
the two strict improvements. It contains the flat left endpoint.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Propagation
open Parabolic
open Parabolic.Graph (Field Label Plane slope)
open Continuity (times box Incoming Prefix low high Bootstrap a)
open RicciCoordinates (Mat)
open Local (rotate)

variable {b t ε C D CL CG : ℝ} {S : WithTop ℝ} {g k : Field}

theorem propagate {L H : ℝ≥0∞} {u v : ℝ → ℝ≥0∞} (hb : -1 ≤ b)
    (hu : ContinuousOn u (Icc (-1) b)) (hv : ContinuousOn v (Icc (-1) b))
    (hu₀ : u (-1) = 0) (hv₀ : v (-1) = 0)
    (gain : ∀ t ∈ Icc (-1) b, u t ≤ L → v t ≤ H → u t < L ∧ v t < H) :
    u b ≤ L ∧ v b ≤ H := by
  let I := Icc (-1) b
  let A := {t : I | u t ≤ L ∧ v t ≤ H}
  have hc : IsClosed A :=
    (isClosed_le hu.restrict continuous_const).inter (isClosed_le hv.restrict continuous_const)
  have ho : IsOpen A := by
    have he : A = {t : I | u t < L ∧ v t < H} :=
      Set.ext fun t => ⟨fun h => gain t t.property h.1 h.2,fun h => ⟨h.1.le,h.2.le⟩⟩
    rw [he]
    exact (isOpen_lt hu.restrict continuous_const).inter (isOpen_lt hv.restrict continuous_const)
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hh := (show IsClopen A from ⟨hc,ho⟩).eq_univ
    ⟨⟨-1,left_mem_Icc.mpr hb⟩,hu₀.trans_le bot_le,hv₀.trans_le bot_le⟩
  exact show (⟨b,right_mem_Icc.mpr hb⟩ : I) ∈ A from hh.symm ▸ mem_univ _

structure History (b : ℝ) (g : Field) (f dt : Label → ℝ) where
  U : ℝ → ℝ≥0∞
  V : ℝ → ℝ≥0∞
  cont_U : ContinuousOn U (Icc (-1) b)
  cont_V : ContinuousOn V (Icc (-1) b)
  low_eq : ∀ t ∈ Icc (-1) b, ∀ h : Prefix t f dt, U t = low t h.cap g f dt
  high_eq : ∀ t ∈ Icc (-1) b, ∀ h : Prefix t f dt, V t = high t h.cap g f dt
  lapse : ∀ t ∈ Icc (-1) b, ∀ w ∈ box t, ‖a g f dt w - 1‖ₑ ≤ U t

theorem slope_bound (u : Incoming g k S) (ht : (t:WithTop ℝ) < S) :
    ∀ w ∈ box t, ‖slope u.solution.f w‖ ≤ 1 :=
  fun w hw => (u.slope _ ⟨hw.1.1,(WithTop.coe_le_coe.mpr hw.1.2).trans_lt ht⟩ w.2).le.trans
    (Continuation.ε₀_le.trans (by norm_num))

structure Result (C ε D CL CG : ℝ) (g k : Field) (Q : RicciCoordinates.Mat 3)
    {S : WithTop ℝ} (u : Incoming (rotate Q g) (rotate Q k) S) (b : ℝ) : Prop where
  graph : NormalizedPrefix C ε g k Q u b
  bootstrap : Bootstrap u ε D b
  bounds : SpatialBounds.Bounds b graph.prefix.cap Q g u.solution.f u.solution.dt ε D CL CG

variable {Q : RicciCoordinates.Mat 3} (u : Incoming (rotate Q g) (rotate Q k) S)
    (hp : Continuity.Prepared C ε g k) (hQ : NormalizedPrefix.Axes Q)
    (hf : ∀ t ∈ times (-1), ∀ y, u.solution.f (t,y) = t)
    (hb : b ∈ Icc (-1:ℝ) 2) (hs : (b:WithTop ℝ) < S)
    (hist : History b (rotate Q g) u.solution.f u.solution.dt)
    (hD : 1 ≤ D) (hsmall : D*ε ≤ 1/8)

include hp hQ hf hb hs hist hsmall in
theorem normalize (ht : t ∈ Icc (-1) b) (hu : hist.U t ≤ ENNReal.ofReal (D*ε)) :
    NormalizedPrefix C ε g k Q u t := by
  have htS := (WithTop.coe_le_coe.mpr ht.2).trans_lt hs
  refine ⟨hp,hQ,⟨ht.1,ht.2.trans hb.2⟩,htS,hf,slope_bound u htS,?_⟩
  intro w hw
  have hh := (hist.lapse t ht w hw).trans (hu.trans (ENNReal.ofReal_le_ofReal hsmall))
  rw [← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hh
  exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩

include hp hQ hf hb hs hist hD hsmall in
theorem of_history (improve : ∀ t,
    ∀ h : NormalizedPrefix C ε g k Q u t, Bootstrap u ε D t →
      SpatialBounds.Bounds t h.prefix.cap Q g u.solution.f u.solution.dt ε D CL CG) :
    Result C ε D CL CG g k Q u b := by
  have h₀ : ((-1:ℝ):WithTop ℝ) < S := (WithTop.coe_le_coe.mpr hb.1).trans_lt hs
  have hF := Continuity.Flat.collar u (hp.rotated hQ.orthogonal).local_data h₀
  have hP := Continuity.incoming_prefix u (show (-1:ℝ) ∈ Icc (-2:ℝ) 2 by norm_num) h₀
  have hu₀ := (hist.low_eq _ (left_mem_Icc.mpr hb.1) hP).trans (hF.low_zero hP)
  have hv₀ := (hist.high_eq _ (left_mem_Icc.mpr hb.1) hP).trans (hF.high_zero hP)
  have H (t : ℝ) (ht : t ∈ Icc (-1) b) (hu : hist.U t ≤ ENNReal.ofReal (D*ε))
      (hv : hist.V t ≤ ENNReal.ofReal (D^2*ε)) : Result C ε D CL CG g k Q u t := by
    have hn := normalize u hp hQ hf hb hs hist hsmall ht hu
    have hb' := hn.boot hD ((hist.low_eq t ht _).symm.trans_le hu)
      ((hist.high_eq t ht _).symm.trans_le hv)
    exact ⟨hn,hb',improve t hn hb'⟩
  suffices hh : hist.U b ≤ ENNReal.ofReal (D*ε) ∧ hist.V b ≤ ENNReal.ofReal (D^2*ε) from
    H b (right_mem_Icc.mpr hb.1) hh.1 hh.2
  refine propagate hb.1 hist.cont_U hist.cont_V hu₀ hv₀ ?_
  intro t ht hu hv
  have hh := H t ht hu hv
  have hd := zero_lt_one.trans_le hD
  have he := hp.positive_size
  rw [hist.low_eq t ht hh.graph.prefix,hist.high_eq t ht hh.graph.prefix]
  exact ⟨hh.bounds.norms.low_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (mul_pos hd he)).mpr (by nlinarith [mul_pos hd he])),
    hh.bounds.norms.high_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (sq_pos_of_pos hd) he)).mpr (by nlinarith [mul_pos (sq_pos_of_pos hd) he]))⟩

end Curvature.Initial.Propagation
