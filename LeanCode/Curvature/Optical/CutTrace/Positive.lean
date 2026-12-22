import Curvature.Optical.CutTrace.Positive.Energy
import Curvature.Optical.CutTrace.Positive.Entries

/-!
# Uniform positive regularity for the six curvature trace estimates

For `st:a16-null-curvature:trace`, one common constant controls every
component of each real tensor of rank at most two. The initial and
terminal times belong to the domain of the half-order estimate.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab RealEnergy)
open Sharp.Frame (Leaf ListSpace SlabField Word Smooth Regular spatialGradient orderOne
  orderOne_nonneg)
open Sobolev (L2Class axis Hs classicalGradient)
open Planar (Base Geometry strip)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal

variable {K s t η : ℝ} {p q : ℕ}

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 750000

def positiveCost (K : ℝ) : ℝ :=
  1 + ∑ r ∈ Finset.range 3, 35 * readCost K r * K

theorem one_le_positiveCost (hK : 0 < K) : 1 ≤ positiveCost K :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun r _ =>
    mul_nonneg (mul_nonneg (by norm_num) (readCost_pos hK r).le) hK.le)

theorem readCost_bound (hK : 0 < K) (hη : 0 ≤ η) {r : ℕ} (hr : r ≤ 2) :
    35 * (readCost K r * (K * η)) ≤ positiveCost K * η := by
  have hh : 35 * readCost K r * K ≤ positiveCost K := by
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := fun j => 35 * readCost K j * K)
      (fun j _ => mul_nonneg (mul_nonneg (by norm_num) (readCost_pos hK j).le) hK.le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh hη

theorem controlled_entry (A : Geometry K s) {F : SlabField p q}
    (hη : 0 ≤ η) (hf : Smooth s F) (hr : p+q ≤ 2)
    (h : A.energy F ≤ ENNReal.ofReal (K*η)) (i : Word (p+q)) :
    Controlled s (fun z => A.entries F z i) (positiveCost K * η) := by
  obtain ⟨u,a,he,ha,hc⟩ := energy_control hf h hη
  have hp := (A.P 0).pos
  have hb := readCost_bound hp hη hr
  constructor
  · intro t ht
    obtain ⟨v,hv,hn⟩ := half_list a ht
    have hh : ⇑(Hs.realPhysical (by norm_num) v) =ᵐ[volume] fun x => A.entries F (t,x) := by
      rw [hv,he ht]
      exact u.value_classical hf ht
    exact scalar_positive (by norm_num) v
      (hn.trans ((mul_le_mul_of_nonneg_left ha (by norm_num)).trans hb)) hh i
  · have hs : readCost K (p+q) * (K*η) ≤ positiveCost K * η :=
      (le_mul_of_one_le_left (mul_nonneg (readCost_pos hp _).le (mul_nonneg hp.le hη))
        (by norm_num : (1:ℝ) ≤ 35)).trans hb
    refine ⟨control A F,control_nonneg _ _,(control_bound hf u).1,
      hc.trans (ENNReal.ofReal_le_ofReal hs),?_⟩
    filter_upwards [almost_first hf u] with t ht
    obtain ⟨v,hv,hn⟩ := ht
    exact scalar_positive zero_le_one v hn hv i

end Curvature.Optical.CutTrace
