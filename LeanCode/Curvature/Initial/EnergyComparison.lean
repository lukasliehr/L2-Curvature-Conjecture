import Curvature.Initial.EnergyComparison.Metric
import Curvature.Initial.EnergyComparison.Ordered

/-!
# Data norm comparison on the energy space

Lemma `st:active-inverse:selected:metric`. All four norms are defined
on the entire energy space. No initial membership in the order-two
domain is needed in either direction of the comparison.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.EnergyComparison
open Parabolic.Graph (Field)
open Inversion (X G η n₁)
open FIO (Scalar)
open FIO.Spectral (Energy)
open FIO.Homogeneous (Dot Hessian Partials)
open Sobolev (L2Class axis Gradient HasWeakGradient HasWeakDeriv S₃)
open MetricCoefficients (One Two Gamma Gamma_mul scalarNorm oneNorm twoNorm)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field}


variable (hg : Inversion.Metric g) (hη : η g ≤ 1/2)
    (hsmall : 9 * ENNReal.ofReal S₃ * n₁ (G g) ≤ 1/4)

include hg hη hsmall

theorem comparison (z : Energy) :
    E z / 4 ≤ Eg g z ∧ Eg g z ≤ 4 * E z ∧ D z / 4 ≤ Dg g z ∧ Dg g z ≤ 4 * D z :=
  ⟨(energy hg hη z).bounds.1,(energy hg hη z).bounds.2,
    ((position hg hη hsmall z.fst.gradient).add (velocity hg hη z.snd)).bounds⟩

theorem finite_iff (z : Energy) : Dg g z < ⊤ ↔ D z < ⊤ := by
  obtain ⟨_,_,hl,hu⟩ := comparison hg hη hsmall z
  rw [ENNReal.div_le_iff' (by norm_num) (by norm_num)] at hl
  exact ⟨fun h => hl.trans_lt (ENNReal.mul_lt_top (by norm_num) h),
    fun h => hu.trans_lt (ENNReal.mul_lt_top (by norm_num) h)⟩

theorem metric_domain (z : Energy) :
    Dg g z < ⊤ ↔ (∃ h, Hessian z.fst h) ∧ (∃ p, Partials z.snd p) :=
  (finite_iff hg hη hsmall z).trans (D_finite_iff z)

end Curvature.Initial.EnergyComparison
