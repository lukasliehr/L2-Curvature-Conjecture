import Curvature.Optical.Bootstrap.Joint.Fixed
import Curvature.Optical.Bootstrap.Joint.Inputs
import Curvature.Optical.Bootstrap.Joint.Cap

/-!
# Closing the two Fourier sums

In `st:fd112-2:mass`, first use the fixed point in the unweighted
product L² space to bound the mixed sum. Returning to the original
two equations once gives the stronger sums of time suprema, with
no a priori finiteness of either Fourier norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab time Q primitive)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy M)
open Resolvent (Slab mixed gradient)
open Sobolev (Gradient L2Class)
open Planar.Euclidean (Output)
open Planar.Bands (realFourier)
open Integrated (term)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {V W E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

variable {K B L : ℝ} (I : Inputs A K)

def traceCost (K₀ : ℝ) (p : Profiles) (B : ℝ) :=
  2 * (capCost K₀ p + (B+B))

theorem traceCost_nonneg (K₀ : ℝ) (p : Profiles) (hB : 0 ≤ B) :
    0 ≤ traceCost K₀ p B :=
  mul_nonneg (by norm_num) (add_nonneg (capCost_nonneg _ _) (add_nonneg hB hB))

private theorem sum_bound {a b k e m x y : ℝ≥0∞}
    (hk : 2*k ≤ 1/2) (hm : m ≤ 2*((a+e)+(b+e)))
    (hx : x ≤ a+e+k*m) (hy : y ≤ b+e+k*m) : x+y ≤ 2*((a+b)+(e+e)) := by
  have he : 2*(1/2:ℝ≥0∞) = 1 := by
    rw [mul_one_div,ENNReal.div_self (by norm_num) (by norm_num)]
  have hh : k*m + k*m ≤ a+e+(b+e) := by
    rw [← two_mul,← mul_assoc]
    refine (mul_le_mul' hk hm).trans_eq ?_
    rw [← mul_assoc,mul_comm (1/2:ℝ≥0∞),he,one_mul]
  refine (add_le_add hx hy).trans ?_
  rw [add_add_add_comm (a+e),← add_add_add_comm a e b e,two_mul]
  exact add_le_add le_rfl hh

theorem close {k : ℝ≥0∞} (hB : 0 ≤ B)
    (ht : Estimate C s (knownTrace A I) (ENNReal.ofReal (B*η)))
    (hm : Estimate C s (knownMass A I) (ENNReal.ofReal (B*η)))
    (hf : Response C s (linearTrace A I.Tχ) k)
    (hg : Response C s (linearMass A I.Tζ) k) (hk : 2*k ≤ 1/2) :
    ClassicalPath (s := s) (A.setting.list A.w) ∧ ClassicalPath (s := s) A.mass ∧
      A.besov (A.setting.list A.w) + A.besov A.mass ≤ ENNReal.ofReal (traceCost K₀ p B * η) := by
  obtain ⟨hi,hj,hcap⟩ := cap_paths A
  obtain ⟨u,hu,hu',hp,hp'⟩ := fixed_response A (x := actual A I)
    (Trace.w_smooth A) (trace_equation A I) hi ht hf I.chi.last
  obtain ⟨v,hv,hv',hq,hq'⟩ := fixed_response A (x := actual A I)
    (mass_smooth A) (mass_equation A I) hj hm hg I.zeta.last
  have hx : actual A I = (u,v) + (hf.op (actual A I),hg.op (actual A I)) := Prod.ext hu hv
  have hb : size C (u,v) < ⊤ := by
    have hh := add_le_add hu' hv'
    rw [add_add_add_comm] at hh
    exact hh.trans_lt (ENNReal.add_lt_top.mpr ⟨hcap.trans_lt ENNReal.ofReal_lt_top,
      ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩⟩)
  obtain ⟨hs,hs'⟩ := solve A.family.time hf hg hk hx hb
  refine ⟨hp.continuous,hq.continuous,(sum_bound hk
    (hs.trans (mul_le_mul_right (add_le_add hu' hv') _)) (hp' hs') (hq' hs')).trans ?_⟩
  have hη := A.positive
  have hc := capCost_nonneg K₀ p
  refine (mul_le_mul_right (add_le_add hcap le_rfl) _).trans_eq ?_
  rw [traceCost,mul_assoc,add_mul,add_mul,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity)
    (by positivity),ENNReal.ofReal_ofNat]

def radius (L : ℝ) := (4*L)⁻¹

theorem radius_pos (hl : 1 ≤ L) : 0 < radius L := by unfold radius; positivity

theorem small_response (hl : 1 ≤ L) (hs : h + η ≤ radius L) :
    2 * ENNReal.ofReal (L*(h+η)) ≤ 1/2 := by
  have he : (4*L) * (h+η) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*L)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_one,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Curvature.Optical.Bootstrap.Joint
