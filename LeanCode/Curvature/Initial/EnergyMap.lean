import Curvature.Initial.EnergyMap.Density
import Curvature.Initial.EnergyComparison
import Curvature.Initial.CauchyRows
import Curvature.Initial.CauchyOrigin

/-!
# Energy realization and order-two Cauchy data

Lemma `st:fd091-1:energy`. Both equivalences are compositions of
the same two physical rows with the two coordinate identifications.
The inverse order test allows either second-order size to be finite.
No lower frequency cutoff is used for the last representation.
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

theorem agreement : CauchyOrigin.Agrees D (synthesis a).toContinuousLinearMap :=
  fun f => ⟨position a f,velocity a f⟩

theorem origin {R : ℝ} (hR : 0 < R) {f : X} (hf : CauchyOrigin.Bounded R f) :
    CauchyOrigin.Represents D (synthesis a).toContinuousLinearMap f :=
  CauchyOrigin.origin D _ (agreement a) hR hf

theorem inverse_formula (z : Energy) (i : Fin 2) :
    CauchyRows.rep ((synthesis a).symm z) i 0 = 0 ∧
    CauchyRows.rep ((synthesis a).symm z) i =ᵐ[volume]
      (fun ξ => ‖ξ‖⁻¹ • a.A.symm (J₁ z) i ξ) :=
  ⟨CauchyRows.rep_zero _ _,inverse_rep a z i⟩

structure Estimates (a : Rows D B) : Prop where
  forward (x : X) :
    max (E (synthesis a x)) (Eg g (synthesis a x)) ≤ ENNReal.ofReal (cost B) * ‖scale x‖ₑ
  forward₂ (x : X₂) :
    max (EnergyComparison.D (base (synthesis₂ a x))) (Dg g (base (synthesis₂ a x))) ≤
      ENNReal.ofReal (cost B) * ‖CauchyRows.power x‖ₑ
  inverse (z : Energy) :
    ‖(synthesis a).symm z‖ₑ ≤ ENNReal.ofReal (cost B) * min (E z) (Eg g z)
  inverse₂ (z : Energy) (hf : EnergyComparison.D z < ⊤ ∨ Dg g z < ⊤) :
    ∃ x : X₂, CauchyRows.value x = (synthesis a).symm z ∧
      (∑ i, ‖CauchyRows.square (CauchyRows.power x) i‖ₑ) ≤
        ENNReal.ofReal (cost B) * min (EnergyComparison.D z) (Dg g z)
  smooth (x : X₂) : ∃ v : ℕ → FIO.Spectral.Core,
    Tendsto (fun n => CauchyRows.tests₂ (v n)) atTop (𝓝 x) ∧
    Tendsto (fun n => tests (v n)) atTop (𝓝 (CauchyRows.value x)) ∧
    Tendsto (fun n => synthesis₂ a (CauchyRows.tests₂ (v n))) atTop (𝓝 (synthesis₂ a x)) ∧
    Tendsto (fun n => physical g (synthesis a (tests (v n)) -
      synthesis a (CauchyRows.value x))) atTop (𝓝 0)

theorem estimates (hη : Inversion.η g ≤ 1/2)
    (hδ : 9 * ENNReal.ofReal Sobolev.S₃ * Inversion.δ g gbar ≤ 1/4) : Estimates a := by
  have hm := (le_add_self : Inversion.n₁ (Inversion.G g) ≤
    Inversion.η g + Inversion.n₁ (Inversion.G g)).trans (Inversion.eta_bound g gbar)
  have he := EnergyComparison.comparison D.physical hη ((mul_le_mul_right hm _).trans hδ)
  exact ⟨fun x => output a x (he _).2.1,fun x => output₂ a x (he _).2.2.2,
    fun z => input a z (he _).1,fun z => input₂ a z (he _).2.2.1,
    fun x => simultaneous a x (fun z => (he z).2.1) (fun z => (he z).2.2.2)⟩

theorem energy (hη : Inversion.η g ≤ 1/2)
    (hδ : 9 * ENNReal.ofReal Sobolev.S₃ * Inversion.δ g gbar ≤ 1/4) :
    (∃! U : X →L[ℂ] Energy, OnTests D U) ∧
    CauchyOrigin.Agrees D (synthesis a).toContinuousLinearMap ∧
    (∀ x, base (synthesis₂ a x) = synthesis a (CauchyRows.value x)) ∧
    (∀ z, CauchyRows.value ((synthesis₂ a).symm z) = (synthesis a).symm (base z)) ∧
    (∀ {R : ℝ}, 0 < R → ∀ {f : X}, CauchyOrigin.Bounded R f →
      CauchyOrigin.Represents D (synthesis a).toContinuousLinearMap f) ∧
    Estimates a :=
  ⟨exists_unique a,agreement a,lift_forward a,lift_inverse a,fun {_} hr {_} hf => origin a hr hf,
    estimates a hη hδ⟩

end Curvature.Initial.EnergyMap
