import Curvature.Optical.Bootstrap.Joint.Known.Algebra
import Curvature.Optical.Bootstrap.Joint.Substitution
import Curvature.Optical.Bootstrap.Joint.Coefficients
import Curvature.Optical.Bootstrap.Joint.Cubic

/-!
# Known primitives of the joint trace and mass system

Steps 2 and 3 of `st:fd112-2:mass`. Pair each potential derivative
with its energy coefficient and each remainder with the multiplier
on the same list. The total estimate retains the actual signs in
both source fields. It is independent of the two unknown bulk inputs.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (Cutoff slab)
open Sharp.Euclidean (M)
open Heat (Profiles)
open BroadFace.Chart (dP)

variable {C : Cutoff} {p : Profiles} {K₀ h η s K : ℝ} (A : SmallFace C p K₀ h η s)
    (I : Inputs A K)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

namespace Known

open Coefficients (H_smooth H_energy H_M tau_smooth tau_energy tau_M
  nH_smooth nH_M nTau_smooth nTau_M dn_smooth dn_M)

def traceCost (K₀ K : ℝ) :=
  let k := Coefficients.cost K₀
  |(-2:ℝ)| * pairCost Trace.contract k K K +
    pairCost Trace.scale k (Low.vCost K₀) (Defect.errorCost K₀) +
    cCost Trace.scale.flip k (Cubic.cost K₀)

def massCost (K₀ K : ℝ) :=
  let k := Coefficients.cost K₀
  let l := Cubic.cost K₀
  |(-4:ℝ)| * pairCost Mass.pairGrad k K K + |(2:ℝ)| * pairCost Mass.pairRho k K K +
    |(4:ℝ)| * cCost Mass.pairGrad k l + |(4:ℝ)| * cCost Mass.pairGrad k l +
    cCost (innerSL ℝ : Two →L[ℝ] Two →L[ℝ] ℝ) k l +
    cCost Mass.product k l + cCost Mass.product k l

theorem trace : Bound C s η (knownTrace A I) (traceCost K₀ K) := by
  have hχ := pair A Trace.contract (H_smooth A) (H_energy A) (H_M A)
    (le_self_add.trans I.chi.estimate) I.chi.weak (le_add_self.trans I.chi.estimate)
  have hd := pair A Trace.scale (tau_smooth A) (tau_energy A) (tau_M A)
    A.Pd_flat (pd_time A) A.Gd_bound
  have hn : M s (A.setting.list (dP A.setting.n)) ≤
      ENNReal.ofReal (Coefficients.cost K₀ * (h+η)) :=
    (dn_M A).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left A.input.ray.1) (Coefficients.cost_nonneg _)))
  have hq := cubic A Trace.scale.flip (dn_smooth A) hn (Cubic.trace A)
  exact ((hχ.smul (-2)).sub hd).add hq

theorem mass : Bound C s η (knownMass A I) (massCost K₀ K) := by
  have hζ := pair A Mass.pairGrad (H_smooth A) (H_energy A) (H_M A)
    (le_self_add.trans I.zeta.estimate) I.zeta.weak (le_add_self.trans I.zeta.estimate)
  have hρ := pair A Mass.pairRho (tau_smooth A) (tau_energy A) (tau_M A)
    (le_self_add.trans I.bound) I.pair (le_add_self.trans I.bound)
  have hd := cubic A Mass.pairGrad (H_smooth A) (H_M A) (Cubic.dnZeta A)
  have hs := cubic A Mass.pairGrad (nH_smooth A) (nH_M A) (Cubic.zetaSquare A)
  have ht := cubic A (innerSL ℝ) (nH_smooth A) (nH_M A) (Cubic.tauBarH A)
  have hp := cubic A Mass.product (nTau_smooth A) (nTau_M A) (Cubic.hatPair A)
  have hq := cubic A Mass.product (nTau_smooth A) (nTau_M A) (Cubic.quadratic A)
  have h₀ := (hζ.smul (-4)).sub (hρ.smul 2)
  have h₁ := (h₀.add (hd.smul 4)).sub (hs.smul 4)
  exact ((h₁.add ht).add hp).sub hq

end Known

def knownCost (K₀ K : ℝ) := max 1 (max (Known.traceCost K₀ K) (Known.massCost K₀ K))

theorem knownCost_one (K₀ K : ℝ) : 1 ≤ knownCost K₀ K := le_max_left _ _

theorem known :
    Estimate C s (knownTrace A I) (ENNReal.ofReal (knownCost K₀ K * η)) ∧
      Estimate C s (knownMass A I) (ENNReal.ofReal (knownCost K₀ K * η)) :=
  ⟨(Known.trace A I).estimate.mono (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) A.positive.le)),
    (Known.mass A I).estimate.mono (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) A.positive.le))⟩

theorem known_measurable :
    AEStronglyMeasurable (knownTrace A I) (slab s) ∧ AEStronglyMeasurable (knownMass A I) (slab s) :=
  ⟨(Known.trace A I).measurable,(Known.mass A I).measurable⟩

end Curvature.Optical.Bootstrap.Joint
