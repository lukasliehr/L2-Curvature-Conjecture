import Curvature.Initial.EnergyMap
import Curvature.FIO.Coercivity
import Curvature.Initial.SelectedPerturbation

/-!
# The two compatible inverse maps for the signed physical data
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedInverse
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Data Sign p)
open Optical.NormalData (plus minus)
open CauchyRows (Rows X X₂)
open FIO.Coercivity (Hypotheses AnnularBound velocity spatial)
open FIO.Spectral (Energy)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {τ : ℝ} {D : Data g h u (3/2)}
    {d : FIO.Branch.Data}

open EnergyMap (synthesis synthesis₂ cost base)
open EnergyComparison (Eg E Dg)

def rows (H : Hypotheses D d τ) : Rows D 4 where
  one := by norm_num
  A := H.A
  A₁ := H.A₁
  compatible := H.compatible
  realizes := H.realizes
  forward x := (H.base_bounds x).2.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  inverse y := (H.base_inverse y).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  forward_first x := (H.derivative_bounds x).2
  inverse_first := H.derivative_inverse

theorem cost_ge : 2 ≤ cost 4 := by
  have hh : (1:ℝ) ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  unfold cost
  linarith

/-- All conclusions use a single equivalence on the energy space.
The two tests of finiteness in the order-two inverse remain alternatives. -/
structure Realization (D : Data g h u (3/2)) (r : Rows D 4) : Prop where
  unique : ∃! T : X →L[ℂ] Energy, EnergyMap.OnTests D T
  agrees : CauchyOrigin.Agrees D (synthesis r).toContinuousLinearMap
  forward : ∀ x, base (synthesis₂ r x) = synthesis r (CauchyRows.value x)
  inverse : ∀ z, CauchyRows.value ((synthesis₂ r).symm z) = (synthesis r).symm (base z)
  original : ∀ {R : ℝ}, 0 < R → ∀ {f : X}, CauchyOrigin.Bounded R f →
    CauchyOrigin.Represents D (synthesis r).toContinuousLinearMap f
  estimates : EnergyMap.Estimates r

theorem realize (H : Hypotheses D d τ) (hη : Inversion.η g ≤ 1/2)
    (hδ : 9 * ENNReal.ofReal Sobolev.S₃ * Inversion.δ g h ≤ 1/4) : Realization D (rows H) := by
  obtain ⟨hu,ha,hf,hi,ho,he⟩ := EnergyMap.energy (rows H) hη hδ
  exact ⟨hu,ha,hf,hi,ho,he⟩

end Curvature.Initial.SelectedInverse
