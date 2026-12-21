import Curvature.Initial.ForcedStrip.VectorTrace.Path
import Curvature.Initial.ForcedStrip.VectorTrace.Regular
import Curvature.Initial.ForcedStrip.Angular.Collar

/-!
# Time trace for the three coordinates of the remainder

Proposition 49.20 (`st:initial-angular:vector-trace-prop`).
Pass from the zero value on the open collar to the incoming graph,
then use the strong path at every time. The ordinary supremum thus
bounds the essential supremum in the conclusion.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open PlanarHeat (I measure mem l2)
open Sobolev (Hs)
open Norms (Horizontal Represents size timeMeasure timeLp timeSup leafH mixedH horizontal)
open Phase (coordinate)
open Trace (Strong high low middle base)

attribute [local instance 50] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536

variable {F : Phase} {w : Sphere} {φ : Ambient → ℝ}

theorem scalar_trace (hφ : Regular (F.S w) φ) (hp : F.C1Path w φ)
    (h₀ : ∀ x ∈ collar w, φ x = 0) :
    mixedH F w 2 2 φ < ⊤ ∧ F.timeHalf w φ < ⊤ ∧
    timeSup (fun s => leafH F w s (5/4) φ) ≤ mixedH F w 2 2 φ + F.timeHalf w φ ∧
    mixedH F w 2 0 φ ≤ 3 * F.timeHalf w φ := by
  obtain ⟨p,hc,hr⟩ := hp
  let v := derivWithin p (I 2)
  have he := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc
    (by norm_num : (-2:ℝ) < 2))).mp hc
  have hv : ContinuousOn v (I 2) := he.2
  have hd : ∀ s ∈ I 2, HasDerivWithinAt p (v s) (I 2) s :=
    fun s hs => (he.1 s hs).hasDerivWithinAt
  have hu : ∀ s ∈ I 2, Continuous (fun y => (F.pullScalar w φ s y : ℂ)) :=
    fun s hs => Complex.continuous_ofReal.comp ((Leaf.smooth_of_regular hφ s).pull_continuous hs)
  have hi (y : Plane) : (F.pullScalar w φ (-2) y : ℂ) = 0 := by
    have hh : ((-2:ℝ),y) ∈ Continuity.box 2 := ⟨⟨le_rfl,by norm_num⟩,trivial⟩
    rw [Phase.pullScalar,regular_incoming hφ h₀ ⟨F.mem w hh,F.u_X w hh⟩,Complex.ofReal_zero]
  have hz : p (-2) = 0 := by
    have hs : (-2:ℝ) ∈ times 2 := ⟨le_rfl,by norm_num⟩
    apply Hs.physical_injective (by norm_num : (0:ℝ) ≤ 3)
    rw [map_zero]
    apply Lp.ext
    refine (Hs.representative_ae (by norm_num) _ _).symm.trans ?_
    rw [← Trace.representative (hu _ hs) (hr _ hs)]
    exact EventuallyEq.trans (.of_forall hi) (Lp.coeFn_zero _ _ _).symm
  obtain ⟨ha,hb,hvel,_,_,hl⟩ := Trace.graph_trace hu hr hc hi
  rw [mixed_eq (by norm_num : (2:ℝ) ≤ 3) hc.continuousOn hr,
    velocity_eq hv hvel,mixed_eq (by norm_num : (0:ℝ) ≤ 3) hc.continuousOn hr]
  refine ⟨ha.2,hb.2,?_,?_⟩
  · refine iSup₂_le fun s hs => ?_
    change leafH F w s (5/4) φ ≤ _
    rw [leafH,((hr s hs).lower (by norm_num : (5:ℝ)/4 ≤ 3)).size_eq,← ofReal_norm]
    have hn : ‖middle (p s)‖ ≤ l2 2 (high ∘ p) + l2 2 (low ∘ v) := by
      refine le_of_sq_le_sq ?_ (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      exact (Trace.at_time hc.continuousOn hv hd hz hs).trans
        (by nlinarith only [sq_nonneg (l2 2 (high ∘ p)),sq_nonneg (l2 2 (low ∘ v))])
    refine (ENNReal.ofReal_le_ofReal hn).trans (ENNReal.ofReal_add_le.trans ?_)
    exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
  · have hm := mem (base.continuous.comp_continuousOn hc.continuousOn)
    have h₃ : l2 2 (base ∘ p) ≤ 3 * l2 2 (low ∘ v) := hl.trans
      (mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
        ENNReal.toReal_nonneg)
    have hh := ENNReal.ofReal_le_ofReal h₃
    rw [l2,l2,ENNReal.ofReal_toReal hm.2.ne,ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal hb.2.ne,ENNReal.ofReal_ofNat] at hh
    exact hh

namespace Fields

variable {g : Field} {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}
    {B : Ambient → AmbientTensor 1 1} {c : Ambient} {ε : ℝ} (h : Fields F g w V T B c ε)

def timeCostSum (F : Phase) (w : Sphere) (V : Ambient → Ambient) (c : Ambient) :=
  ∑ i, F.timeHalf w (coordinate (V - fun _ => c) i)

include h

theorem component_trace (i : Fin 3) :
    let f := coordinate (V - fun _ => c) i
    mixedH F w 2 2 f < ⊤ ∧ F.timeHalf w f < ⊤ ∧
    timeSup (fun s => leafH F w s (5/4) f) ≤ mixedH F w 2 2 f + F.timeHalf w f ∧
    mixedH F w 2 0 f ≤ 3 * F.timeHalf w f := by
  exact scalar_trace (regular_component (regular_remainder h.regular c) i) (h.path i)
    fun x hx => by simp [coordinate,h.incoming x hx]

theorem finite_M : M F w V c < ⊤ := by
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun i _ => (h.component_trace i).1,
    ENNReal.sum_lt_top.mpr fun i _ => ?_⟩
  exact (h.component_trace i).2.2.1.trans_lt (ENNReal.add_lt_top.mpr
    ⟨(h.component_trace i).1,(h.component_trace i).2.1⟩)

theorem M_le :
    M F w V c ≤ 2 * horizontal F w 2 2 (coordinate (V - fun _ => c)) + timeCostSum F w V c := by
  rw [M,two_mul,add_assoc]
  refine add_le_add le_rfl ?_
  rw [horizontal,timeCostSum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (h.component_trace i).2.2.1

theorem zero_le_time :
    horizontal F w 2 0 (coordinate (V - fun _ => c)) ≤ 3 * timeCostSum F w V c := by
  rw [timeCostSum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (h.component_trace i).2.2.2

end Fields
end Curvature.Initial.ForcedStrip.VectorTrace
