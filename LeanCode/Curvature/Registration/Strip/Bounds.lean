import Curvature.Registration.StripData.Speed
import Curvature.Registration.SignedReference.Projection
import Curvature.Registration.BoostDerivatives.Level

/-!
# The four reference suprema used for a single strip

For `st:fd188-1:strip`, extension of the second form by zero
preserves its length, and the lapse lower bound costs a factor of two
when differentiating the logarithm.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)

namespace UnitSlab
variable {terminal : Bool} (R : UnitSlab terminal)

theorem second_le_H1 (s : R.J) : R.kSize s 2 ≤ R.kH1 s := by
  let z := R.kSize s 2
  have he : z = (z^2)^(1/2 : ℝ) := by
    simpa using (ENNReal.pow_rpow_inv_natCast (show (2:ℕ) ≠ 0 by decide) z).symm
  exact he.trans_le (ENNReal.rpow_le_rpow le_self_add (by norm_num))

theorem second_observer (s : R.J) (x : R.Slice s) :
    R.C.metric.observerNorm (normal_unit (R.C.timelike x.val))
        (extendedSecondField A R.C.metric R.τ x.val) =
      (R.slab.level s).kLength x :=
  Boost.observer_second_leaf R.C.metric R.C.dim R.C.clock R.C.timelike
    ((R.slab.level s).smooth.mdifferentiable (by simp) x)
    (fun q : R.Slice s => q.property) (R.slab.level s).spatial

theorem log_lapse_tensor (s : R.J) (x : R.Slice s) :
    capDlog A R.g R.J R.τ s x =
      (R.n x.val)⁻¹ • (Tensor.oneFormEquiv _).symm
        (mvfderiv S (R.n ∘ R.j s) x).toLinearMap := by
  let H := (Real.hasDerivAt_log (lapse_pos (R.C.timelike x.val)).ne').hasFDerivAt
  have hd : MDifferentiableAt S 𝓘(ℝ,ℝ) (R.n ∘ R.j s) x :=
    ((R.C.metric.smooth_lapse R.C.clock R.C.timelike).mdifferentiable x.val).comp x
      ((R.slab.level s).smooth.mdifferentiable (by simp) x)
  rw [capDlog,← map_smul]
  apply congrArg (Tensor.oneFormEquiv _).symm
  apply LinearMap.ext
  intro v
  have h := mfderiv_comp_apply x H.differentiableAt.mdifferentiableAt hd v
  erw [mfderiv_eq_fderiv,H.fderiv] at h
  exact h.trans (mul_comm (mvfderiv S (R.n ∘ R.j s) x v) (R.n x.val)⁻¹)

theorem log_lapse_le (hl : ∀ q, 1/2 ≤ R.n q) (s : R.J) (x : R.Slice s) :
    ENNReal.ofReal ((R.slab.level s).logLength x) ≤ 2 * R.lapseGradient := by
  let G := (R.slab.level s).spatial
  let T := (Tensor.oneFormEquiv _).symm (mvfderiv S (R.n ∘ R.j s) x).toLinearMap
  have h₀ : 0 ≤ G.tensorNorm T := Real.sqrt_nonneg _
  have hn : 0 < R.n x.val := lapse_pos (R.C.timelike _)
  have he : (R.slab.level s).logLength x = (R.n x.val)⁻¹ * G.tensorNorm T := by
    obtain ⟨b,hb⟩ := G.exists_ortho x
    have H := (Tensor.metricNorm_properties (L := G.flat x) (b := b)
      (fun i j => hb i j) T T (R.n x.val)⁻¹).2.2
    rw [abs_of_pos (inv_pos.mpr hn)] at H
    change G.tensorNorm (capDlog A R.g R.J R.τ s x) = _
    rw [R.log_lapse_tensor]
    exact H
  have hi : (R.n x.val)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hn]; linarith [hl x.val]
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hi h₀)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  apply mul_le_mul_right
  apply le_iSup_of_le s
  apply le_iSup_of_le x
  exact le_rfl

end UnitSlab

namespace SignedWitness
variable {p : FamilyParameters} {η d : ℝ} (B : SignedWitness true p.M η)
    (hd : 0 < d) (hη : 0 < η)

theorem reference_bound : (B.reference hd hη).Bounded := by
  let m := ENNReal.ofReal (p.M * η)
  let R := B.reference hd hη
  have hq (q : ℝ≥0∞) : R.qLp q = ⨆ s, B.R.kSize s q := by
    apply iSup_congr
    intro s
    have he : (fun x : B.R.Slice s => R.q x.val) = (B.R.slab.level s).kLength :=
      funext (B.R.second_observer s)
    rw [he]
    rfl
  have hk : R.qLp 2 ≤ m := by
    rw [hq]
    exact (iSup_mono B.R.second_le_H1).trans B.bounds.kH1_le
  have hk' : R.qLp 6 ≤ m := (hq 6).trans_le B.bounds.kSize_six
  have hw : R.wLp ≤ m := B.bounds.dkSize_le
  have hl : R.logSup ≤ 2 * m := iSup_le fun s => iSup_le fun x =>
    (B.R.log_lapse_le B.bounds.lapse s x).trans (mul_le_mul_right B.bounds.lapseGradient_le _)
  have hm : 0 ≤ p.M * η := mul_nonneg (zero_le_one.trans p.one_le) hη.le
  refine (add_le_add (add_le_add (add_le_add hk hk') hw) hl).trans ?_
  change m + m + m + 2 * m ≤ ENNReal.ofReal (p.A * (6*η))
  rw [two_mul]
  unfold m
  rw [← ENNReal.ofReal_add hm hm,← ENNReal.ofReal_add (by positivity) hm,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold FamilyParameters.A
  linarith

end SignedWitness
end Curvature.Registration
