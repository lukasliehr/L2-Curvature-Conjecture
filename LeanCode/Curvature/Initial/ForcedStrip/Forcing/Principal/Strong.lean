import Curvature.Initial.ForcedStrip.Forcing.Principal.Basic

/-!
# Products in the scalar part of the principal forcing

For `st:initial-angular:r-forcing`, place q, θ and the projected
lapse gradient in the uniform leaf second norm. Estimate their
partners in the strip second norm. This factorization keeps the
undifferentiated variation v attached to the background terms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open Norms (timeSup leafH leafLp stripSup stripLp mixedH mixedLp magnitude multiplier)
open Low (vectorSize)
open LapseMultipliers (reciprocal)
open FirstNormal.Bulk (Estimate)
open VectorTrace.Elliptic (form_le)
open VectorTrace (regular_dP regular_prod)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

namespace Principal

section
variable (F : Phase) (g : Field) (w : Sphere) (d : Direction w)

def low (x : Ambient) :=
  |F.q g w x| + 6 * magnitude g (F.thetaArray g w) x +
    2 * vectorSize g (F.dP g w (F.a g w)) x

def high (x : Ambient) :=
  8 * (|F.laplaceP g w (F.v w g d) x| + |F.v w g d x| *
    (|F.laplaceP g w (F.a g w) x| + vectorSize g (F.dP g w (F.q g w)) x))

end

private theorem factor {a l h p q u v E t z : ℝ} (ha : |a| ≤ 2) (hl : |l| ≤ 2)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (hz : 0 ≤ z)
    (hh : |h| ≤ 3*t) (hg : |u| ≤ p*z) (D : ℝ) :
    |-l^2 * (q+a*h) * D + (l^3*q + l^2*h)*v*E - 2*l^3*v*u| ≤
      (|q| + 6*t + 2*p) * (8 * (|D| + |v| * (|E| + z))) := by
  have h₂ : |l|^2 ≤ 4 := (pow_le_pow_left₀ (abs_nonneg _) hl 2).trans_eq (by norm_num)
  have h₃ : |l|^3 ≤ 8 := (pow_le_pow_left₀ (abs_nonneg _) hl 3).trans_eq (by norm_num)
  have h₁ : |-l^2 * (q+a*h) * D| ≤ 4 * (|q| + 2*(3*t)) * |D| := by
    rw [abs_mul,abs_mul,abs_neg,abs_pow]
    refine mul_le_mul_of_nonneg_right (mul_le_mul h₂ ?_ (abs_nonneg _) (by norm_num)) (abs_nonneg _)
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul ha hh (abs_nonneg _) (by norm_num)
  have h₄ : |(l^3*q + l^2*h)*v*E| ≤ (8*|q| + 4*(3*t))*|v| * |E| := by
    rw [abs_mul,abs_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((abs_add_le ..).trans ?_) (abs_nonneg _)) (abs_nonneg _)
    rw [abs_mul,abs_mul,abs_pow,abs_pow]
    exact add_le_add (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _))
      (mul_le_mul h₂ hh (abs_nonneg _) (by norm_num))
  have h₅ : |2*l^3*v*u| ≤ 2*8*|v| * (p*z) := by
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
      (by norm_num)) (abs_nonneg _)) hg (abs_nonneg _) (by positivity)
  refine (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₄)) h₅).trans ?_)
  rw [← sub_nonneg]
  ring_nf
  positivity

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {x : Ambient} {f : Ambient → ℝ} {V : Ambient → Ambient}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "v" => F.v w g d
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "E" => F.laplaceP g w (F.a g w)
local notation "θ" => F.thetaArray g w
local notation "L₂" => reciprocal F g w 2
local notation "L₃" => reciprocal F g w 3
local notation "X" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal CL
local notation "A₀" => ENNReal.ofReal (CL*ε)
local notation "S" => F.S w

include H

theorem low_continuous (w : Sphere) : ContinuousOn (low F g w) (F.S w) :=
  ((((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn).abs.add
    (continuousOn_const.mul (FirstNormal.Bulk.theta_continuous H w))).add
      (continuousOn_const.mul (FirstNormal.Bulk.p_continuous H w))

theorem low_bound (w : Sphere) :
    timeSup (fun s => leafLp F g w s 2 (low F g w)) ≤ 9 * A₀ := by
  refine iSup₂_le fun s hs => ?_
  have hθ : leafLp F g w s 2 (magnitude g (F.thetaArray g w)) ≤ A₀ := by
    have hh := FirstNormal.theta_sup H w
    rw [← ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)] at hh
    exact (le_iSup₂_of_le s hs le_rfl).trans hh
  have hq := FirstNormal.q_leaf_two H w hs
  have hp := FirstNormal.p_leaf_two H w hs
  have hu := VectorTrace.Bulk.pull_measurable
    (F := F) (w := w) (g := g)
    ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn hs
  have ht := VectorTrace.Bulk.pull_measurable (g := g) (FirstNormal.Bulk.theta_continuous H w) hs
  have hv := VectorTrace.Bulk.pull_measurable (g := g) (FirstNormal.Bulk.p_continuous H w) hs
  have hl := eLpNorm_add_le (hu.norm.add (ht.const_smul (6:ℝ))) (hv.const_smul (2:ℝ))
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hm := eLpNorm_add_le hu.norm (ht.const_smul (6:ℝ)) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have he := hl.trans (add_le_add hm le_rfl)
  simp only [eLpNorm_norm,eLpNorm_const_smul,← ofReal_norm,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6),Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] at he
  refine le_trans (le_of_eq ?_) (he.trans ((add_le_add (add_le_add hq (mul_le_mul_right hθ _))
    (mul_le_mul_right hp _)).trans_eq (by ring)))
  refine congrArg (fun u => eLpNorm u 2 (F.chartArea g w s)) ?_
  funext y
  simp only [Phase.pullScalar,low,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs]

theorem strong_smooth : ContDiffOn ℝ ∞ (strong F g w d) S := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hv := H.inverse.regular_v H.ambient d
  have hq := (H.inverse.joint_q H.ambient).restrict w
  have hm := ((H.inverse.joint_H H.ambient).restrict w).smooth
  have h₂ := (LapseMultipliers.regular H w 2).smooth
  have h₃ := (LapseMultipliers.regular H w 3).smooth
  have hg := ((((H.ambient.joint_form F).restrict w).apply
    ((H.inverse.joint_dP_a H.ambient).restrict w)).apply (regular_dP H hq)).smooth
  exact (((h₂.neg.mul (hq.smooth.add (ha.smooth.mul hm))).mul (laplace_smooth H hv)).add
    ((((h₃.mul hq.smooth).add (h₂.mul hm)).mul hv.smooth).mul (laplace_smooth H ha))).sub
      (((contDiffOn_const.mul h₃).mul hv.smooth).mul hg)

omit H in
theorem abs_estimate {A : ℝ≥0∞} (he : Estimate F g w 2 f A) :
    Estimate F g w 2 (fun x => |f x|) A := by
  refine ⟨he.continuous.abs,?_⟩
  simpa only [stripLp,← Real.norm_eq_abs,eLpNorm_norm] using he.bound

include hsmall

theorem strong_point (hx : x ∈ S) :
    |strong F g w d x| ≤ low F g w x * high F g w d x := by
  have ha := H.inverse.a_pos H.ambient.data.positive w hx
  have hu := Volume.lapse_bound H w x hx
  have hb : |a x| ≤ 2 := by rw [abs_of_pos ha]; linarith [(abs_le.mp hu).2]
  have hi := LapseMultipliers.inv_bound H w hsmall hx
  exact factor hb ((abs_of_pos hi.1).trans_le hi.2) (Norms.length_nonneg _ _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (mean_bound H w x)
    (form_le (H.ambient.data.positive x) _ _) _

theorem high_two : Estimate F g w 2 (high F g w d) (504 * C * X) := by
  have hv := (H.inverse.regular_v H.ambient d).smooth.continuousOn.abs
  have hz : stripSup F w (fun x => |v x|) ≤ X := by
    have he : stripSup F w v ≤ F.A₁ w g d :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    refine le_trans ?_ (he.trans (le_add_self.trans le_self_add))
    exact iSup₂_le fun y hy => le_iSup₂_of_le y hy (by simp [← ofReal_norm])
  have hm := (abs_estimate (First.E_two H hsmall w)).add (First.dq_two H w) (by norm_num)
  have ht := ((abs_estimate (First.laplace_v_two H hsmall d)).add
    (hm.left hv) (by norm_num)).scale 8
  refine ⟨ht.continuous,ht.bound.trans ?_⟩
  norm_num only [Nat.cast_ofNat]
  have h₁ : mixedH F w 2 2 v ≤ X :=
    (FirstNormal.A₁_two F g d).trans (le_add_self.trans le_self_add)
  have h₂ : A₀ ≤ C := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
    (zero_le_one.trans H.ambient.constant) H.ambient.unit)
  exact (mul_le_mul_right (add_le_add
    (mul_le_mul_right (mul_le_mul_right h₁ _) _)
    (mul_le_mul' hz (add_le_add (mul_le_mul_right (mul_le_mul_right h₂ _) _) h₂))) _).trans_eq
      (by ring)

end Principal
end Curvature.Initial.ForcedStrip.Forcing
