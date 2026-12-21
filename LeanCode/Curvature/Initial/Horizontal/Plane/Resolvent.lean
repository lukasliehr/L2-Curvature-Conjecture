import Curvature.Heat.Scale
import Curvature.Sobolev.OrderZero
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The scalar multiplier for the plane resolvent

For `st:fd062-2:plane`, use the same physical representative
and the stored weighted Plancherel class at every order.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal InnerProductSpace Topology Real ComplexOrder
noncomputable section

namespace Curvature.Initial.Horizontal.Plane
open Sobolev (Domain L2Class Hs weight weight_pos)
open Heat (IsPositiveContraction Y)
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

abbrev X := Domain 2
abbrev H := L2Class 2 ℂ
abbrev Space (s : ℝ) := Hs s 2 ℂ

def unitary : H ≃ₗᵢ[ℂ] H := Lp.fourierTransformₗᵢ X ℂ

def lift (s : ℝ) : H ≃ₗᵢ[ℂ] Space s :=
  unitary.trans (Hs.store s 2 ℂ).symm

theorem lift_apply (s : ℝ) (u : H) (ξ : X) :
    (lift s u).frequency ξ = weight ξ ^ (-s) • unitary u ξ := rfl

variable {d : ℝ}

def multiplier (d : ℝ) (ξ : X) := (1 + 4*π^2*‖ξ‖^2)^(-d)

theorem multiplier_eq (d : ℝ) (ξ : X) :
    multiplier d ξ = weight ξ ^ (-(2*d)) := by
  rw [multiplier,← Sobolev.weight_sq,← Real.rpow_natCast_mul (weight_pos ξ).le]
  norm_num

def symbol (hd : 0 < d) (ξ : X) : Y :=
  ⟨multiplier d ξ,by
    rw [multiplier_eq]
    exact ⟨(Real.rpow_pos_of_pos (weight_pos ξ) _).le,
      Real.rpow_le_one_of_one_le_of_nonpos (Sobolev.one_le_weight ξ) (by linarith)⟩⟩

def resolvent (hd : 0 < d) : H →L[ℂ] H :=
  (Hs.physical (by positivity : 0 ≤ 2*d)).comp (lift (2*d)).toContinuousLinearEquiv.toContinuousLinearMap

variable (hd : 0 < d)

theorem frequency (u : H) :
    ⇑(unitary (resolvent hd u)) =ᵐ[volume] fun ξ => multiplier d ξ • unitary u ξ :=
  (Hs.fourier_physical (by positivity : 0 ≤ 2*d) (lift (2*d) u)).trans
    (.of_forall fun ξ => by dsimp only; rw [lift_apply,multiplier_eq])

theorem injective : Function.Injective (resolvent hd) :=
  (Hs.physical_injective (by positivity : 0 ≤ 2*d)).comp (lift (2*d)).injective

theorem contraction : ‖resolvent hd‖ ≤ 1 :=
  (resolvent hd).opNorm_le_bound zero_le_one fun u => by
    rw [one_mul]
    exact (Hs.physical_norm_le _ (lift (2*d) u)).trans_eq ((lift (2*d)).norm_map u)

theorem pairing (u v : H) :
    ⟪u,resolvent hd v⟫_ℂ = ∫ ξ, multiplier d ξ • ⟪unitary u ξ,unitary v ξ⟫_ℂ := by
  rw [← unitary.inner_map_map,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [frequency hd v] with ξ h
  rw [h,← Complex.coe_smul,inner_smul_right,Complex.real_smul]

theorem selfAdjoint : IsSelfAdjoint (resolvent hd) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪resolvent hd u,v⟫_ℂ = ⟪u,resolvent hd v⟫_ℂ
  rw [pairing hd,← unitary.inner_map_map,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [frequency hd u] with ξ h
  rw [h,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.real_smul]

theorem nonnegative (u : H) : 0 ≤ ⟪u,resolvent hd u⟫_ℂ := by
  rw [pairing hd]
  refine integral_nonneg fun ξ => ?_
  rw [Pi.zero_apply]
  refine smul_nonneg (symbol hd ξ).property.1 ?_
  rw [inner_self_eq_norm_sq_to_K]
  change 0 ≤ (↑‖unitary u ξ‖ : ℂ)^2
  rw [← Complex.ofReal_pow,Complex.zero_le_real]
  exact sq_nonneg _

theorem positive : IsPositiveContraction (resolvent hd) :=
  ⟨selfAdjoint hd,nonnegative hd,contraction hd⟩

end Curvature.Initial.Horizontal.Plane
