import Curvature.Initial.EnergyMap.Graph
import Curvature.Initial.CauchyRows.Bounds

/-!
# The two Cauchy bijections

Lemma `st:fd091-1:energy`, steps 2 and 3. Compose bounded
equivalences at the two orders and prove they induce the same
base map. Even the formulas on smooth annular tests determine
the full map uniquely.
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

open Parabolic.Graph (Field)
open Inversion (Inputs Data Seed)
open CauchyRows (X X₂ Rows scale first cauchy annular tests smoothCore)

variable {g gbar : Field} {u : Seed} {R₀ B : ℝ} {D : Data g gbar u R₀} (a : Rows D B)

def synthesis : X ≃L[ℂ] Energy := (scale.trans a.A).trans J₁.symm

def synthesis₂ : X₂ ≃L[ℂ] E₂ := (first.trans a.A₁).trans realize

theorem forward (f : X) : synthesis a f = J₁.symm (a.A (scale f)) := rfl
theorem inverse (z : Energy) : (synthesis a).symm z = scale.symm (a.A.symm (J₁ z)) := rfl

theorem position (f : Inputs) :
    ⇑(synthesis a (annular f)).fst.value =ᵐ[volume] (cauchy D f).1 := a.position_class f

theorem velocity (f : Inputs) :
    ⇑(synthesis a (annular f)).snd =ᵐ[volume] (cauchy D f).2 := a.velocity_class f

theorem scaled_output (f : X) : J₁ (synthesis a f) = a.A (scale f) := J₁.apply_symm_apply _

theorem scaled_input (z : Energy) :
    scale ((synthesis a).symm z) = a.A.symm (J₁ z) := scale.apply_symm_apply _

theorem inverse_rep (z : Energy) (i : Fin 2) :
    CauchyRows.rep ((synthesis a).symm z) i =ᵐ[volume]
      (fun ξ => ‖ξ‖⁻¹ • a.A.symm (J₁ z) i ξ) := by
  rw [← scaled_input a z]
  exact EventuallyEq.rfl

theorem lift_forward (f : X₂) :
    base (synthesis₂ a f) = synthesis a (CauchyRows.value f) := by
  apply J₁.injective
  change J₁ (base (realize (a.A₁ (first f)))) = _
  rw [realize_value,a.compatible,CauchyRows.first_value,scaled_output]

theorem lift_inverse (z : E₂) :
    CauchyRows.value ((synthesis₂ a).symm z) = (synthesis a).symm (base z) := by
  apply (synthesis a).injective
  rw [← lift_forward,(synthesis₂ a).apply_symm_apply,(synthesis a).apply_symm_apply]

theorem second_iff (f : X) : FiniteOrder (synthesis a f) ↔ f ∈ range CauchyRows.value := by
  rw [← domain,scaled_output,a.first_iff,CauchyRows.order_iff]

def OnTests (D : Data g gbar u R₀) (U : X →L[ℂ] Energy) :=
  ∀ v : FIO.Spectral.Core, ⇑(U (tests v)).fst.value =ᵐ[volume] (cauchy D (smoothCore v)).1 ∧
    ⇑(U (tests v)).snd =ᵐ[volume] (cauchy D (smoothCore v)).2

theorem on_tests : OnTests D (synthesis a).toContinuousLinearMap :=
  fun v => ⟨position a (smoothCore v),velocity a (smoothCore v)⟩

theorem unique {U : X →L[ℂ] Energy} (hu : OnTests D U) :
    U = (synthesis a).toContinuousLinearMap := by
  apply DFunLike.coe_injective
  refine CauchyRows.tests_dense.equalizer U.continuous (synthesis a).continuous
    (funext fun v => ?_)
  apply WithLp.ofLp_injective 1
  exact Prod.ext (FIO.Homogeneous.ext ((hu v).1.trans ((on_tests a) v).1.symm))
    (Lp.ext ((hu v).2.trans ((on_tests a) v).2.symm))

include a in
theorem exists_unique : ∃! U : X →L[ℂ] Energy, OnTests D U :=
  ⟨(synthesis a).toContinuousLinearMap,on_tests a,fun _ => unique a⟩

end Curvature.Initial.EnergyMap
