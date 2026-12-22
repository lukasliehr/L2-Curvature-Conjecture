import Curvature.Initial.NormalLapseEstimate.Estimates
import Curvature.Initial.StripParabolic.Control

/-!
# Scalar source and divergence bounds on one plane

A test of order one half controls a product of an L⁴ factor with
an L² factor, plus an L² term. A further divergence costs one
derivative of its L² primitive. No derivative norm of the
primitive is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


open BranchEnergy (Scalar Slice embed level mixed lift spatial)
open ForcedStrip.Norms (finite_iff)
open ForcedStrip.Measurable (testMap sublevel)
open PlanarMultipliers (fourth four_pos core_rep core_mem physical product_lp)
open StripParabolic (Controlled)
open Sharp.PlaneSobolev (C)

variable {m r q f : Slice} {A B D b : ℝ}

theorem controlled_iff : Controlled b A (embed f) ↔
    0 ≤ A ∧ size b (embed f) ≤ ENNReal.ofReal A := by
  constructor
  · intro h
    refine ⟨h.nonneg,?_⟩
    obtain ⟨u,hu,he⟩ := h
    rw [hu.size_eq,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal he
  rintro ⟨hn,hs⟩
  obtain ⟨u,hu⟩ := finite_iff.mp (hs.trans_lt ENNReal.ofReal_lt_top).ne
  rw [hu.size_eq,← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hn] at hs
  exact ⟨_,hu,hs⟩

theorem scalar_test (hf : Continuous f) (hm : Estimate volume 4 m A)
    (hr : Estimate volume 2 r B) (hq : Estimate volume 2 q D)
    (he : ∀ y, |f y| ≤ m y * r y + q y) :
    Controlled (-1/2) (C (1/2) * A * B + D) (embed f) := by
  have hn := add_nonneg (mul_nonneg (mul_nonneg four_pos.le hm.nonneg) hr.nonneg) hq.nonneg
  have hfc : Continuous (embed f) := Complex.continuous_ofReal.comp hf
  refine controlled_iff.mpr ⟨hn,(sublevel hfc.locallyIntegrable hn _).mpr ?_⟩
  intro φ
  rw [show -(-1/2:ℝ) = 1/2 by ring]
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hm' : MemLp (embed m) 4 volume :=
    ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hm.measurable,
      (BranchEnergy.embed_norm m 4).trans_lt hm.mem.2⟩
  have hcost : lpNorm (embed m) 4 volume ≤ A := by
    rw [← toReal_eLpNorm hm'.1,BranchEnergy.embed_norm,toReal_eLpNorm hm.measurable]
    exact hm.cost
  have hφ := fourth le_rfl (core_rep (1/2) φ)
  have hc : lpNorm (⇑φ) 2 volume ≤ ‖testMap (1/2) φ‖ := by
    have hh := Sobolev.Hs.physical_norm_le (by norm_num : (0:ℝ) ≤ 1/2) (testMap (1/2) φ)
    rwa [Lp.norm_def,eLpNorm_congr_ae (physical (by norm_num) (core_rep (1/2) φ)),
      toReal_eLpNorm (core_mem φ).1] at hh
  have hmφ : MemLp (⇑φ * embed m) 2 volume := hm'.mul hφ.1
  obtain ⟨hi,hb⟩ := Heat.holder ENNReal.inv_two_add_inv_two hmφ hr.mem
  obtain ⟨hj,hd⟩ := Heat.holder ENNReal.inv_two_add_inv_two (core_mem φ) hq.mem
  refine (norm_integral_le_of_norm_le (hi.add hj) ?_).trans ?_
  · filter_upwards with y
    simp only [Pi.mul_apply,Pi.add_apply,embed,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [mul_assoc,← mul_add]
    refine mul_le_mul_of_nonneg_left ((he y).trans ?_) (norm_nonneg _)
    exact add_le_add ((le_abs_self _).trans_eq (abs_mul _ _)) (le_abs_self _)
  simp only [Pi.add_apply]
  rw [integral_add hi hj]
  have hp : lpNorm (⇑φ * embed m) 2 volume ≤ C (1/2) * ‖testMap (1/2) φ‖ * A :=
    (product_lp hφ.1 hm').trans (mul_le_mul hφ.2 hcost lpNorm_nonneg
      (mul_nonneg four_pos.le (norm_nonneg _)))
  exact (add_le_add (hb.trans (mul_le_mul hp hr.cost lpNorm_nonneg
      (mul_nonneg (mul_nonneg four_pos.le (norm_nonneg _)) hm.nonneg)))
    (hd.trans (mul_le_mul hc hq.cost lpNorm_nonneg (norm_nonneg _)))).trans_eq (by ring)

theorem divergence_test (T : Fin 2 → Slice)
    (hs : ∀ i, ContDiff ℝ ∞ (T i)) (ht : ∀ i, Estimate volume 2 (T i) A) :
    Controlled (-1) (2 * A) (embed (fun y => ∑ i, spatial i (T i) y)) := by
  have he : embed (fun y => ∑ i, spatial i (T i) y) = ∑ i,
      Horizontal.FourierDerivative.part i (embed (T i)) := by
    funext y
    simp only [Finset.sum_apply,fun i => BranchEnergy.part_embed i (hs i),embed,
      Complex.ofReal_sum]
  rw [he]
  refine Controlled.pair fun i => ?_
  apply Controlled.derivative (b := 0) _ (BranchEnergy.smooth_embed (hs i)) _ (by norm_num)
  refine controlled_iff.mpr ⟨(ht i).nonneg,?_⟩
  rw [ForcedStrip.Norms.size_zero (BranchEnergy.smooth_embed (hs i)).continuous.aestronglyMeasurable,
    BranchEnergy.embed_norm]
  exact (ht i).bound

end Curvature.Initial.NormalLapseEstimate
