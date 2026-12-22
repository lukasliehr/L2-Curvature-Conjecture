import Curvature.Initial.ScalarFreeze.Geometry
import Curvature.Initial.ScalarPackets.Geometry

/-!
# Comparing the actual scalar integral with its frozen inverse

The enlarged cap, radial interval and angular remainder in
`st:scalar-assembly:freeze` supply the hypotheses of the narrow-cap
comparison. The frame is chosen only at the given common centre.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Φ)
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {R₀ ε B Λ : ℝ} {a : Phase g u R₀}
    {Q : Parameters} {P : Partitions} {L : ℕ} {ν : Sphere} {f : D}

def Partitions.freezeRadius (P : Partitions) (L : ℕ) : ℝ := L + 2 * P.C

theorem Partitions.freezeRadius_one (P : Partitions) (L : ℕ) : 1 ≤ P.freezeRadius L := by
  unfold freezeRadius
  linarith [P.constant,Nat.cast_nonneg (α := ℝ) L]

theorem Partitions.cutoff_ge_one (P : Partitions) (L : ℕ) : 1 ≤ P.cutoff L := by
  change 1 ≤ 16 * (P.freezeRadius L)^2
  nlinarith [P.freezeRadius_one L]

def freezeCost (B H Cq : ℝ) := NarrowCap.constant B (2*H) Cq (27/64) * Cq

theorem freezeCost_nonneg {H Cq : ℝ} (hB : 2 ≤ B) (hH : 1 ≤ H) (hC : 0 ≤ Cq) :
    0 ≤ freezeCost B H Cq :=
  mul_nonneg (NarrowCap.constant_pos hB (by linarith) hC (by norm_num)).le hC

theorem freeze_scales (hB : 2 ≤ B) (hΛ : 1 ≤ Λ) (hcut : P.cutoff L ≤ Λ) :
    NarrowCap.Scales B (2*P.freezeRadius L) Λ (width hΛ).val := by
  have hh : P.freezeRadius L * (width hΛ).val ≤ 1/4 := P.cutoff_width hΛ hcut
  refine ⟨hB,by linarith [P.freezeRadius_one L],hΛ,(width hΛ).property.1,?_,?_⟩
  · rw [show (-1/2:ℝ) = -(1/2) by ring]
    exact le_rfl
  linarith [Real.pi_gt_three]

theorem freeze_support (hB : 2 ≤ B) (hΛ : 1 ≤ Λ) (hcut : P.cutoff L ≤ Λ)
    (hf : f ∈ band Λ B) (hs : AngleSupport f (cap ν (P.freezeRadius L * (width hΛ).val))) :
    NarrowCap.supported
      (NarrowCap.band (CapArea.frame ν) B Λ (width hΛ).val (2*P.freezeRadius L)) f.val := by
  have s := freeze_scales hB hΛ hcut
  filter_upwards [hf,hs] with ξ h₁ h₂ hξ
  by_contra hn
  apply hξ
  rw [NarrowCap.mem_band _ s]
  have hi : Differentiate.unit ξ ∈ cap ν (P.freezeRadius L * (width hΛ).val) :=
    by_contra fun h => hn (h₂ h)
  refine ⟨by_contra fun h => hn (h₁ h),?_⟩
  rw [cap,Metric.mem_closedBall] at hi
  refine hi.trans ?_
  have hw := (width hΛ).property.1
  nlinarith [mul_nonneg (zero_le_one.trans (P.freezeRadius_one L)) hw.le]

theorem Phase.freeze_eq (a : Phase g u R₀) (hB : 2 ≤ B) (hΛ : 1 ≤ Λ)
    (hcut : P.cutoff L ≤ Λ) (hf : f ∈ band Λ B)
    (hs : AngleSupport f (cap ν (P.freezeRadius L * (width hΛ).val))) :
    a.M plus f = NarrowCap.transform (CapArea.frame ν) B Λ (width hΛ).val
      (2*P.freezeRadius L) u (fun _ _ => 1) f.val := by
  have h := freeze_support hB hΛ hcut hf hs
  have he := (NarrowCap.band_compact (CapArea.frame ν) (freeze_scales hB hΛ hcut)).measurableSet
  funext x
  change Bounds.integral (Inversion.p u plus) (fun _ => (1:ℂ)) f.val x = _
  rw [Inversion.p,Optical.NormalData.signed_plus,Bounds.integral,NarrowCap.transform,
    ← integral_indicator he]
  apply congrArg (Differentiate.normalization • ·)
  apply integral_congr_ae
  filter_upwards [h,Measure.ae_ne (volume : Measure Space) 0] with ξ hξ hn
  by_cases hx : ξ ∈ NarrowCap.band (CapArea.frame ν) B Λ (width hΛ).val (2*P.freezeRadius L)
  · rw [indicator_of_mem hx,Bounds.kernel,if_neg hn,smul_eq_mul,mul_one,mul_one,
      PhaseExponential.e,Complex.ofReal_mul,mul_assoc Complex.I,mul_comm Complex.I]
  rw [indicator_of_notMem hx,Bounds.kernel,if_neg hn,hξ hx,mul_zero,zero_smul]

namespace Comparison
variable (hc : Comparison Q ε R₀ u)
include hc

theorem affine_bound (x : Space) : NarrowCap.AffineBound u x (Q.Cq * ε) := by
  refine ⟨x,fun w j hj => ?_⟩
  let G := fun w => Bounds.deviation u (x,w)
  change Coercivity.size G j w ≤ _
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg Q.q_nonneg hc.size.1.le)).mp
  have ht : ENNReal.ofReal (Coercivity.size G j w) ≤ roundC2 G :=
    (le_iSup (fun v => ENNReal.ofReal (Coercivity.size G j v)) w).trans
      (Finset.single_le_sum (f := fun k => ⨆ v, ENNReal.ofReal (Coercivity.size G k v))
        (fun _ _ => bot_le) (Finset.mem_range.mpr (by omega)))
  exact ht.trans ((le_iSup (fun y => roundC2 (fun z => Bounds.deviation u (y,z))) x).trans
    ((le_add_right le_rfl).trans hc.close))

theorem freeze (a : Phase g u R₀) (hB : 2 ≤ B) (hΛ : 1 ≤ Λ)
    (hcut : P.cutoff L ≤ Λ) (hf : f ∈ band Λ B)
    (hs : AngleSupport f (cap ν (P.freezeRadius L * (width hΛ).val))) :
    extended (a.M plus f - frozen u ν f) ≤
      ENNReal.ofReal (freezeCost B (P.freezeRadius L) Q.Cq * ε * ‖f.val‖) := by
  have hd : Q.Cq * ε ∈ Icc 0 Q.Cq :=
    ⟨mul_nonneg Q.q_nonneg hc.size.1.le,
      mul_le_of_le_one_right Q.q_nonneg (hc.size.2.trans Q.range.2)⟩
  rw [a.freeze_eq hB hΛ hcut hf hs]
  refine (NarrowCap.comparison (CapArea.frame ν) (freeze_scales hB hΛ hcut) a.smooth
    (hc.center ν) (by norm_num) Q.q_nonneg hd hc.affine_bound
    (freeze_support hB hΛ hcut hf hs)).trans_eq ?_
  rw [freezeCost,← mul_assoc]

theorem freeze_mem (a : Phase g u R₀) (hB : 2 ≤ B) (hΛ : 1 ≤ Λ)
    (hcut : P.cutoff L ≤ Λ) (hf : f ∈ band Λ B)
    (hs : AngleSupport f (cap ν (P.freezeRadius L * (width hΛ).val))) :
    MemLp (a.M plus f - frozen u ν f) 2 volume :=
  ⟨((a.M_continuous plus f).sub (hc.frozen_continuous ν f)).aestronglyMeasurable,
    (hc.freeze a hB hΛ hcut hf hs).trans_lt ENNReal.ofReal_lt_top⟩

theorem freeze_norm (a : Phase g u R₀) (hB : 2 ≤ B) (hΛ : 1 ≤ Λ)
    (hcut : P.cutoff L ≤ Λ) (hf : f ∈ band Λ B)
    (hs : AngleSupport f (cap ν (P.freezeRadius L * (width hΛ).val))) :
    lpNorm (a.M plus f - frozen u ν f) 2 volume ≤
      freezeCost B (P.freezeRadius L) Q.Cq * ε * ‖f.val‖ := by
  have hr := freezeCost_nonneg hB (P.freezeRadius_one L) Q.q_nonneg
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc.freeze a hB hΛ hcut hf hs)
  rwa [extended,toReal_eLpNorm (hc.freeze_mem a hB hΛ hcut hf hs).1,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hr hc.size.1.le) (norm_nonneg _))] at h

theorem freeze_output (a : Phase g u R₀) (hB : 2 ≤ B) (hΛ : 1 ≤ Λ)
    (hcut : P.cutoff L ≤ Λ) (hf : f ∈ band Λ B)
    (hs : AngleSupport f (cap ν (P.freezeRadius L * (width hΛ).val))) :
    MemLp (a.M plus f) 2 volume := by
  simpa only [sub_add_cancel] using (hc.freeze_mem a hB hΛ hcut hf hs).add (hc.frozen_mem ν f)

end Comparison
end Curvature.Initial.ScalarAssembly
