import Curvature.Initial.EnergyMap.Bounds

/-!
# One smooth approximation at both orders

Lemma `st:fd091-1:energy`, step 3. Convergence in the sum norm
of the energy graph controls the two Cartesian terms exactly.
Use the metric comparison for the errors of the same sequence.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.EnergyMap
open Angular (Space)
open Sobolev (L2Class axis Hs)
open Sobolev.Homogeneous (Gradients)
open FIO (Scalar G H₁)
open FIO.Homogeneous (Dot First absolute Partials Hessian)
open FIO.Spectral (Energy energy_norm)
open FIO.Weights (pair pair_sq pair_surj)
open Inversion (values derivatives)

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

open EnergyComparison (E Eg Dg)
open Parabolic.Graph (Field)
open Inversion (Inputs Data Seed)
open CauchyRows (X X₂ Rows scale first cauchy annular tests smoothCore)

variable {g gbar : Field} {u : Seed} {R₀ B : ℝ} {D : Data g gbar u R₀} (a : Rows D B)

def physical (g : Field) (z : Energy) := Eg g z + Dg g z

theorem physical_le (z : E₂) (he : Eg g (base z) ≤ 4 * E (base z))
    (hd : Dg g (base z) ≤ 4 * EnergyComparison.D (base z)) :
    physical g (base z) ≤ 4 * ‖z‖ₑ := by
  rw [graph_energy,mul_add]
  exact add_le_add he hd

theorem physical_convergence {w : ℕ → E₂} {z : E₂} (hh : Tendsto w atTop (𝓝 z))
    (he : ∀ t, Eg g t ≤ 4 * E t)
    (hd : ∀ t, Dg g t ≤ 4 * EnergyComparison.D t) :
    Tendsto (fun n => physical g (base (w n) - base z)) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (a := 4)
    (tendsto_iff_enorm_sub_tendsto_zero.mp hh) (.inr (by norm_num))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro n
  dsimp only
  rw [← map_sub]
  exact physical_le _ (he _) (hd _)

theorem simultaneous (x : X₂)
    (he : ∀ z, Eg g z ≤ 4 * E z)
    (hd : ∀ z, Dg g z ≤ 4 * EnergyComparison.D z) :
    ∃ v : ℕ → FIO.Spectral.Core,
      Tendsto (fun n => CauchyRows.tests₂ (v n)) atTop (𝓝 x) ∧
      Tendsto (fun n => tests (v n)) atTop (𝓝 (CauchyRows.value x)) ∧
      Tendsto (fun n => synthesis₂ a (CauchyRows.tests₂ (v n))) atTop (𝓝 (synthesis₂ a x)) ∧
      Tendsto (fun n => physical g (synthesis a (tests (v n)) -
        synthesis a (CauchyRows.value x))) atTop (𝓝 0) := by
  obtain ⟨v,hv,hv',_⟩ := CauchyRows.simultaneous x
  have hh : Tendsto (fun n => synthesis₂ a (CauchyRows.tests₂ (v n)))
      atTop (𝓝 (synthesis₂ a x)) := ((synthesis₂ a).continuous.tendsto x).comp hv
  refine ⟨v,hv,hv',hh,?_⟩
  have ht := physical_convergence hh he hd
  simp only [lift_forward,CauchyRows.value_tests] at ht
  exact ht

theorem unique_second {U : X₂ →L[ℂ] E₂}
    (hu : ∀ v, base (U (CauchyRows.tests₂ v)) = synthesis a (tests v)) :
    U = (synthesis₂ a).toContinuousLinearMap := by
  apply DFunLike.coe_injective
  refine CauchyRows.tests₂_dense.equalizer U.continuous (synthesis₂ a).continuous
    (funext fun v => base_injective ?_)
  exact (hu v).trans ((lift_forward a _).trans (congrArg (synthesis a)
    (CauchyRows.value_tests v))).symm

end Curvature.Initial.EnergyMap
