import Curvature.Optical.Planar.Multiplier.Real
import Curvature.Sobolev.VectorDistribution

/-!
# Multiplication of represented functions

For `st:fm096-2:leaf-multiplier`, distributional multiplication agrees
with ordinary multiplication whenever the input has a locally integrable
representative. This includes every input of nonnegative order.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Optical.Planar.Multiplier.ComplexAction

open Sharp (X)
open Sobolev (Hs Complexified)
open Sobolev.VectorDistribution (L1Loc complexInjection realInjection complex_agreement
  real_agreement complexInjection_physical realInjection_physical)

variable {E : Type*} [NormedAddCommGroup E] {m : X → ℝ} {a L : ℝ} {hm : ContDiff ℝ ∞ m}

section Complex

variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (A : ComplexAction E hm a L)
local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

theorem ordinary {u : Hs a 2 E} {f : X → E} (hf : LocallyIntegrable f volume)
    (hu : complexInjection a u = L1Loc.injection (L1Loc.ofFunction ℂ hf)) :
    ∃ h : LocallyIntegrable (fun x => coeff m x • f x) volume,
      complexInjection a (A.op u) = L1Loc.injection (L1Loc.ofFunction ℂ h) := by
  have hc : LocallyIntegrable (fun x => coeff m x • f x) volume :=
    locallyIntegrable_iff.mpr fun K hK => (hf.integrableOn_isCompact hK).continuousOn_smul
      (smooth hm).continuous.continuousOn hK
  refine ⟨hc,Subtype.ext (funext fun φ => ?_)⟩
  rw [A.distribution,hu,L1Loc.injection_ofFunction,L1Loc.injection_ofFunction]
  apply integral_congr_ae
  filter_upwards with x
  change (coeff m x * φ x) • f x = φ x • (coeff m x • f x)
  rw [smul_smul,mul_comm]

theorem physical (ha : 0 ≤ a) (u : Hs a 2 E) :
    ⇑(Hs.physical ha (A.op u)) =ᵐ[volume] fun x => coeff m x • Hs.physical ha u x := by
  obtain ⟨h,hh⟩ := A.ordinary _ (complexInjection_physical ha u)
  exact ((complex_agreement ha _ _).mp hh.symm).symm.trans (L1Loc.repr_ofFunction ℂ h)

end Complex

section Real

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : ComplexAction (Complexified E) hm a L)

theorem real_ordinary {u : Hs.realSpace a 2 E} {f : X → E} (hf : LocallyIntegrable f volume)
    (hu : realInjection a u = L1Loc.injection (L1Loc.ofFunction ℝ hf)) :
    ∃ h : LocallyIntegrable (fun x => m x • f x) volume,
      realInjection a (A.realOp u) = L1Loc.injection (L1Loc.ofFunction ℝ h) := by
  have hc : LocallyIntegrable (fun x => m x • f x) volume :=
    locallyIntegrable_iff.mpr fun K hK => (hf.integrableOn_isCompact hK).continuousOn_smul
      hm.continuous.continuousOn hK
  refine ⟨hc,Subtype.ext (funext fun φ => ?_)⟩
  rw [A.real_distribution,hu,L1Loc.injection_ofFunction,L1Loc.injection_ofFunction]
  apply integral_congr_ae
  filter_upwards with x
  change (m x * φ x) • f x = φ x • (m x • f x)
  rw [smul_smul,mul_comm]

theorem real_physical (ha : 0 ≤ a) (u : Hs.realSpace a 2 E) :
    ⇑(Hs.realPhysical ha (A.realOp u)) =ᵐ[volume] fun x => m x • Hs.realPhysical ha u x := by
  obtain ⟨h,hh⟩ := A.real_ordinary _ (realInjection_physical ha u)
  exact ((real_agreement ha _ _).mp hh.symm).symm.trans (L1Loc.repr_ofFunction ℝ h)

end Real
end Curvature.Optical.Planar.Multiplier.ComplexAction
