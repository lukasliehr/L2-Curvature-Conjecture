import Curvature.Optical.CutTrace.Weak
import Curvature.Optical.Planar.Multiplier.Tests

/-!
# Scalar products and coefficient multiplication for weak traces

Keep all coefficients outside the positive-order product. At negative
order their action is tested against compact tests, which ensures it
coincides with the classical product without global integrability of
either derivative being differentiated in the distributional argument.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time)
open Sharp.ProductEnvelope (RealH cost cost_pos)
open Sobolev (Hs)
open Sobolev.VectorDistribution (Test schwartz)

variable {a b B D K : ℝ} {f g : X → ℝ}

namespace Positive

theorem nonneg (h : Positive a f B) : 0 ≤ B := by
  obtain ⟨_,u,hu,_⟩ := h
  exact (norm_nonneg u).trans hu

theorem mono (h : Positive a f B) (hB : B ≤ D) : Positive a f D := by
  obtain ⟨ha,u,hu,hf⟩ := h
  exact ⟨ha,u,hu.trans hB,hf⟩

theorem two (h : Positive a f B) : eLpNorm f 2 volume ≤ ENNReal.ofReal B := by
  obtain ⟨ha,u,hu,hf⟩ := h
  rw [← eLpNorm_congr_ae hf,← Lp.enorm_def,← ofReal_norm,Hs.realPhysical_norm]
  exact ENNReal.ofReal_le_ofReal ((Hs.physical_norm_le ha _).trans hu)

theorem four (h : Positive (1/2) f B) :
    eLpNorm f 4 volume ≤ ENNReal.ofReal (cost * B) := by
  obtain ⟨_,u,hu,hf⟩ := h
  rw [← eLpNorm_congr_ae hf,ENNReal.ofReal_mul cost_pos.le]
  exact (Sharp.ProductEnvelope.real_four Heat.Bands.Cutoff.standard u).trans
    (mul_le_mul_right ((ofReal_norm u).symm.trans_le (ENNReal.ofReal_le_ofReal hu)) _)

theorem product (h : Positive 1 f B) (k : Positive 1 g D) :
    Positive (1/2) (fun y => f y * g y) (cost * B * D) := by
  have hb := h.nonneg
  obtain ⟨_,u,hu,hf⟩ := h
  obtain ⟨_,v,hv,hg⟩ := k
  obtain ⟨w,hw,hn⟩ := Sharp.ProductEnvelope.real_product Heat.Bands.Cutoff.standard
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (r := 1/2) (by norm_num) u v
  refine ⟨by norm_num,w,hn.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hu cost_pos.le) hv (norm_nonneg _)
      (mul_nonneg cost_pos.le hb)),?_⟩
  filter_upwards [hw,hf,hg] with x hx h₁ h₂ using hx.trans (congrArg₂ (· * ·) h₁ h₂)

end Positive

/-- Scalar smooth coefficient controlled in L∞ and homogeneous H¹. -/
structure Coefficient (m : X → ℝ) (K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  sup : ∀ y, |m y| ≤ K
  derivative : eLpNorm (fderiv ℝ m) 2 volume ≤ ENNReal.ofReal K

def multiplierCost (K : ℝ) := Sharp.Fractional.cost (1/2) * (K+K)

theorem multiplierCost_nonneg (h : 0 ≤ K) : 0 ≤ multiplierCost K :=
  mul_nonneg (Sharp.Fractional.cost_pos (by constructor <;> norm_num)).le (add_nonneg h h)

theorem Coefficient.nonneg (h : Coefficient f K) : 0 ≤ K := (abs_nonneg _).trans (h.sup 0)

theorem Coefficient.mono (h : Coefficient f K) (hle : K ≤ B) : Coefficient f B :=
  ⟨h.smooth,fun y => (h.sup y).trans hle,h.derivative.trans (ENNReal.ofReal_le_ofReal hle)⟩

theorem Weak.coeff {m : X → ℝ} (h : Weak a f B) (hm : Coefficient m K)
    (ha : a = 1/2 ∨ a = -(1/2)) :
    Weak a (fun x => m x * f x) (multiplierCost K * B) := by
  have ht : -a = 1/2 ∨ -a = -(1/2) := by rcases ha with rfl|rfl <;> norm_num
  obtain ⟨A⟩ := Planar.Multiplier.both Heat.Bands.Cutoff.standard
    (by constructor <;> norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1) hm.smooth hm.sup hm.nonneg hm.derivative ht
  refine ⟨mul_nonneg (multiplierCost_nonneg hm.nonneg) h.nonneg,
    hm.smooth.continuous.mul h.continuous,fun φ => ?_⟩
  let ψ := Initial.ForcedStrip.Norms.testProduct _ (Planar.Multiplier.smooth hm.smooth) φ
  have he : test (fun x => m x * f x) φ = test f ψ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change φ x * ((m x * f x : ℝ) : ℂ) = (m x : ℂ) * φ x * (f x : ℂ)
    rw [Complex.ofReal_mul,mul_left_comm,mul_assoc]
  rw [he,mul_comm (multiplierCost K),mul_assoc]
  exact (h.bound ψ).trans (mul_le_mul_of_nonneg_left
    (Planar.Multiplier.test_bound hm.smooth A φ) h.nonneg)

theorem product_L2 (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hB : 0 ≤ B) (hf' : eLpNorm f 4 volume ≤ ENNReal.ofReal B)
    (hg' : eLpNorm g 4 volume ≤ ENNReal.ofReal D) :
    eLpNorm (fun x => f x * g x) 2 volume ≤ ENNReal.ofReal (B*D) := by
  rw [ENNReal.ofReal_mul hB]
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  exact (eLpNorm_smul_le_mul_eLpNorm hg hf).trans (mul_le_mul' hf' hg')

theorem product_negative (hf : Continuous f) (hg : Continuous g) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf' : eLpNorm f 4 volume ≤ ENNReal.ofReal B) (hg' : eLpNorm g 4 volume ≤ ENNReal.ofReal D) :
    Weak (-(1/2)) (fun x => f x * g x) (B*D) :=
  Weak.of_L2 (hf.mul hg) (mul_nonneg hB hD)
    (product_L2 hf.aestronglyMeasurable hg.aestronglyMeasurable hB hf' hg')

end Curvature.Optical.CutTrace
