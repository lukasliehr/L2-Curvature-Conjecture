import Curvature.Initial.EnergyMap.Operators
import Curvature.Initial.EnergyComparison.Ordered

/-!
# Cartesian energy and derivative estimates

Lemma `st:fd091-1:energy`. Identify the domain of the extended
derivative norm without assuming in advance that the covariant
Hessian controls all ordinary derivatives.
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

theorem domain_iff (z : Energy) :
    J₁ z ∈ range values ↔ EnergyComparison.D z < ⊤ :=
  (domain z).trans (EnergyComparison.D_finite_iff z).symm

theorem base_iff (z : Energy) : z ∈ range base ↔ EnergyComparison.D z < ⊤ :=
  (intersection z).trans (EnergyComparison.D_finite_iff z).symm

theorem derivative_size {z : Energy} {y : H₁} (hy : values y = J₁ z) :
    EnergyComparison.D z = ‖derivativePair y‖ₑ := by
  obtain ⟨⟨h,hh⟩,⟨p,hp⟩⟩ := (domain z).mp ⟨y,hy⟩
  obtain ⟨h₁,h₂⟩ := derivative_formula hy hh hp
  rw [EnergyComparison.D_eq z hh hp,← h₁,← h₂,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),← derivative_norm,ofReal_norm]

theorem D_base (z : E₂) : EnergyComparison.D (base z) = ‖order z‖ₑ := by
  rw [derivative_size (first_value z),first_order]

theorem graph_energy (z : E₂) :
    ‖z‖ₑ = EnergyComparison.E (base z) + EnergyComparison.D (base z) := by
  rw [EnergyComparison.E_eq,D_base,← ofReal_norm,norm_graph,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm,ofReal_norm]

open Parabolic.Graph (Field)
open Inversion (Inputs Data Seed)
open CauchyRows (X X₂ Rows scale first cauchy annular tests smoothCore)

variable {g gbar : Field} {u : Seed} {R₀ B : ℝ} {D : Data g gbar u R₀} (a : Rows D B)

theorem forward_le (x : X) :
    ‖synthesis a x‖ ≤ √2 * B * ‖scale x‖ := by
  refine (le_J₁ _).trans ?_
  rw [scaled_output,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.forward _) (Real.sqrt_nonneg _)

theorem inverse_le (z : Energy) :
    ‖(synthesis a).symm z‖ ≤ √2 * B * ‖z‖ := by
  refine (CauchyRows.le_scale _).trans ?_
  rw [scaled_input,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((a.inverse _).trans
    (mul_le_mul_of_nonneg_left (J₁_le _) (zero_le_one.trans a.one))) (Real.sqrt_nonneg _)

theorem forward₂_le (x : X₂) :
    ‖order (synthesis₂ a x)‖ ≤ √2 * B * ‖CauchyRows.power x‖ := by
  change ‖order (realize (a.A₁ (first x)))‖ ≤ _
  rw [realize_order]
  refine (derivative_upper _).trans ?_
  rw [mul_assoc,← CauchyRows.square.norm_map (CauchyRows.power x),← CauchyRows.first_radius]
  exact mul_le_mul_of_nonneg_left (a.forward_first _) (Real.sqrt_nonneg _)

theorem inverse₂_le (z : E₂) :
    (∑ i, ‖CauchyRows.square (CauchyRows.power ((synthesis₂ a).symm z)) i‖) ≤
      √2 * B * ‖order z‖ := by
  refine (CauchyRows.sum_le _).trans ?_
  rw [← CauchyRows.first_radius,mul_assoc]
  have he : first ((synthesis₂ a).symm z) = a.A₁.symm (realize.symm z) :=
    first.apply_symm_apply _
  rw [he]
  refine mul_le_mul_of_nonneg_left ((a.inverse_first _).trans ?_) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left ((derivative_lower _).trans_eq
    (congrArg norm (first_order z))) (zero_le_one.trans a.one)

theorem inverse_order (z : Energy) :
    (synthesis a).symm z ∈ range CauchyRows.value ↔ EnergyComparison.D z < ⊤ := by
  rw [← second_iff a,(synthesis a).apply_symm_apply,EnergyComparison.D_finite_iff]
  rfl

end Curvature.Initial.EnergyMap
