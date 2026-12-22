import Curvature.Initial.NormalLapseEstimate.Tests

/-!
# Mixed source bounds on every prefix

The horizontal tests use unweighted plane measure. Integrating their
bounds gives precisely the negative orders of the resolvent estimate.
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
open FirstOrder (product)
open PlanarHeat (measure)

variable {m r q : Label → ℝ} {f : Scalar} {A B D b k a : ℝ}

theorem slice_estimate {v : Slice} (h : MemLp v 2 volume) :
    Estimate volume 2 v (lpNorm v 2 volume) := by
  refine ⟨h.1,lpNorm_nonneg,?_⟩
  rw [← toReal_eLpNorm h.1,ENNReal.ofReal_toReal h.2.ne]

theorem integrated (hr : Two b r B) (hq : Two b q D) (ha : 0 ≤ a)
    (he : ∀ s ∈ times b,
      Estimate volume 2 (fun y => r (s,y)) (lpNorm (fun y => r (s,y)) 2 volume) →
      Estimate volume 2 (fun y => q (s,y)) (lpNorm (fun y => q (s,y)) 2 volume) →
      Controlled k (a * lpNorm (fun y => r (s,y)) 2 volume +
        lpNorm (fun y => q (s,y)) 2 volume) (embed (f s))) :
    mixed b k f ≤ ENNReal.ofReal (a * B + D) := by
  have hm := slice_measurable hr
  have hn := slice_measurable hq
  let X := fun s => ENNReal.ofReal a * slice r s
  have hu : AEMeasurable X (measure b) := aemeasurable_const.mul hm
  have hv : eLpNorm X 2 (measure b) ≤ ENNReal.ofReal a * eLpNorm (slice r) 2 (measure b) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hm.aestronglyMeasurable
      (.of_forall fun s => by rw [enorm_eq_self,enorm_eq_self])
  have ht : ∀ᵐ s ∂measure b, ‖level k f s‖ₑ ≤ ‖(X + slice q) s‖ₑ := by
    filter_upwards [show ∀ᵐ s ∂measure b, s ∈ times b from ae_restrict_mem measurableSet_Icc,
      slice_ae hr,slice_ae hq] with s hs hr' hq'
    have hh := (controlled_iff.mp
      (he s hs (slice_estimate hr') (slice_estimate hq'))).2
    rw [ENNReal.ofReal_add (mul_nonneg ha lpNorm_nonneg) lpNorm_nonneg,
      ENNReal.ofReal_mul ha,← toReal_eLpNorm hr'.1,← toReal_eLpNorm hq'.1,
      ENNReal.ofReal_toReal hr'.2.ne,ENNReal.ofReal_toReal hq'.2.ne] at hh
    rw [enorm_eq_self,enorm_eq_self]
    exact hh
  rw [ENNReal.ofReal_add (mul_nonneg ha hr.nonneg) hq.nonneg,ENNReal.ofReal_mul ha]
  exact (eLpNorm_mono_enorm_ae ht).trans
    ((eLpNorm_add_le hu.aestronglyMeasurable hn.aestronglyMeasurable (by norm_num)).trans
      (add_le_add (hv.trans (mul_le_mul_right (slice_bound hr) _)) (slice_bound hq)))

theorem mixed_scalar (hm : Four b m A) (hr : Two b r B) (hq : Two b q D)
    (hA : 0 ≤ A) (hf : ∀ s ∈ times b, Continuous (f s))
    (he : ∀ s ∈ times b, ∀ y, |f s y| ≤ m (s,y) * r (s,y) + q (s,y)) :
    mixed b (-1/2) f ≤ ENNReal.ofReal (C (1/2) * A * B + D) :=
  integrated hr hq (mul_nonneg four_pos.le hA) fun s hs h₁ h₂ =>
    scalar_test (hf s hs) (hm s hs) h₁ h₂ (he s hs)

theorem mixed_divergence (hm : Four b m A) (hr : Two b r B) (hq : Two b q D)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hf : ∀ s ∈ times b, Continuous (f s))
    (T : Fin 2 → Scalar)
    (hs : ∀ s ∈ times b, ∀ i, ContDiff ℝ ∞ (T i s))
    (ht : ∀ s ∈ times b, ∀ i y, |T i s y| ≤ a * r (s,y))
    (he : ∀ s ∈ times b, ∀ y, |f s y - ∑ i, spatial i (T i s) y| ≤
      m (s,y) * r (s,y) + q (s,y)) :
    mixed b (-1) f ≤ ENNReal.ofReal ((2*a + C (1/2) * A) * B + D) := by
  refine integrated hr hq (add_nonneg (mul_nonneg (by norm_num) ha) (mul_nonneg four_pos.le hA)) ?_
  intro s hst h₁ h₂
  let V : Slice := fun y => ∑ i, spatial i (T i s) y
  have hv : Continuous V := continuous_finsetSum _ fun i _ =>
    (BranchEnergy.smooth_spatial _ (hs s hst i)).continuous
  have hu := divergence_test (fun i => T i s) (hs s hst) fun i =>
    (h₁.scale ha).dominated (hs s hst i).continuous.aestronglyMeasurable
      (.of_forall (ht s hst i))
  have hh := (scalar_test ((hf s hst).sub hv) (hm s hst) h₁ h₂ (he s hst)).lower
    (by norm_num : (-1:ℝ) ≤ -1/2)
  have hsum : embed (f s) = embed V + embed (f s - V) := by
    funext y
    simp [embed]
  rw [hsum]
  exact (hu.add hh).enlarge (by ring_nf; exact le_rfl)

theorem mixed_l2 (hr : Two b r B) (hf : ∀ s ∈ times b, Continuous (f s))
    (he : ∀ s ∈ times b, ∀ y, |f s y| ≤ r (s,y)) :
    mixed b 0 f ≤ ENNReal.ofReal B := by
  refine le_trans (eLpNorm_mono_enorm_ae ?_) (slice_bound hr)
  filter_upwards [show ∀ᵐ s ∂measure b, s ∈ times b from ae_restrict_mem measurableSet_Icc]
    with s hs
  rw [enorm_eq_self,enorm_eq_self,level,lift,ForcedStrip.Norms.size_zero (f := embed (f s))
    (Complex.continuous_ofReal.comp (hf s hs)).aestronglyMeasurable,BranchEnergy.embed_norm]
  exact eLpNorm_mono fun y => by
    simpa only [Real.norm_eq_abs] using (he s hs y).trans (le_abs_self _)

theorem mixed_pair {F : BranchEnergy.Vector} (_hA : 0 ≤ A)
    (h : ∀ i, mixed b k (F i) ≤ ENNReal.ofReal A) :
    BranchEnergy.mixedVector b k F ≤ ENNReal.ofReal (2*A) := by
  apply (ENNReal.pow_right_strictMono (by decide : (2:ℕ) ≠ 0)).le_iff_le.mp
  dsimp only [BranchEnergy.mixedVector]
  rw [BranchEnergy.length_sq,Fin.sum_univ_two,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  apply le_trans (add_le_add (pow_le_pow_left₀ zero_le (h 0) 2)
    (pow_le_pow_left₀ zero_le (h 1) 2))
  rw [mul_pow,← two_mul]
  exact mul_le_mul_left (by norm_num) _

end Curvature.Initial.NormalLapseEstimate
