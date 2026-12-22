import Curvature.Initial.SelectedUnscaled.Basic

/-!
# Same inverse at the next derivative order
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.SelectedUnscaled
open FIO.Spectral (Energy)
open Parabolic.Graph (Field)
open Inversion (Data Seed)
open CauchyRows (Rows scale first)
open EnergyMap (J₁ synthesis synthesis₂ E₂)
open EnergyComparison (E Eg Dg)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000


variable {g gbar : Field} {u : Seed} {R₀ : ℝ} {D : Data g gbar u R₀}
    (r : Rows D 4)

open EnergyMap (base)
open CauchyRows (power square)

def equiv₂ : FIO.X₁ ≃L[ℂ] E₂ := scaled (first.symm.trans (synthesis₂ r))

def input₂ (h : FIO.X₁) := first.symm ((cF:ℂ) • h)

theorem scaled_value (h : FIO.X₁) :
    scale (CauchyRows.value (input₂ h)) = (cF:ℂ) • FIO.value h := by
  rw [← CauchyRows.first_value,input₂,first.apply_symm_apply,map_smul]

theorem scaled_radius (h : FIO.X₁) : square (power (input₂ h)) = (cF:ℂ) • FIO.radius h := by
  rw [← CauchyRows.first_radius,input₂,first.apply_symm_apply,map_smul]

theorem second_formula (h : FIO.X₁) : equiv₂ r h = synthesis₂ r (input₂ h) := by
  rw [input₂,map_smul,map_smul]
  rfl

theorem lift_forward (h : FIO.X₁) : base (equiv₂ r h) = Q r (FIO.value h) := by
  rw [second_formula,EnergyMap.lift_forward,EnergyMap.forward,scaled_value,map_smul,map_smul]
  rfl

theorem lift_inverse (z : E₂) :
    FIO.value ((equiv₂ r).symm z) = inverse r (base z) := by
  have he := lift_forward r ((equiv₂ r).symm z)
  rw [(equiv₂ r).apply_symm_apply] at he
  rw [he,inverse_Q]

theorem velocity (h : FIO.X₁) :
    ∃ v : FIO.Homogeneous.Dot, ⇑v.value =ᵐ[volume] ⇑(Q r (FIO.value h)).snd :=
  ((EnergyMap.finite_iff _).mp ((EnergyMap.intersection _).mp ⟨_,lift_forward r h⟩)).2

theorem inverse_order (z : E₂) :
    inverse r (base z) ∈ Set.range FIO.value :=
  ⟨_,lift_inverse r z⟩

end Curvature.Initial.SelectedUnscaled
