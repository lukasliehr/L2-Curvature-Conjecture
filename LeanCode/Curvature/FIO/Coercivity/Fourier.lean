import Curvature.FIO.Coercivity.Inputs

/-!
# Componentwise Fourier equivalence of the first-order domains

Lemma 26.11 (`st:fd028-2:coercivity`). The specified value and
weak derivative maps of the physical pair produce the two entries
of the graph. The inverse uses the scalar characterization of H¹
at each coordinate, with the normalization fixed in Part 5.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ComplexConjugate
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Band Dstar)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


open Initial.Inversion (values derivatives target_sq)
open Sobolev (Hs)

def fourier : G ≃ₗᵢ[ℂ] H where
  toFun y := WithLp.toLp 2 fun i => frequency (y i)
  invFun x := WithLp.toLp 2 fun i => frequency.symm (x i)
  left_inv y := PiLp.ext fun i => frequency.symm_apply_apply (y i)
  right_inv x := PiLp.ext fun i => frequency.apply_symm_apply (x i)
  map_add' y z := PiLp.ext fun i => map_add frequency (y i) (z i)
  map_smul' c y := PiLp.ext fun i => map_smul frequency c (y i)
  norm_map' y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (frequency.norm_map (y i))

theorem fourier_apply (y : G) (i : Fin 2) : fourier y i = frequency (y i) := rfl
theorem inverse_apply (x : H) (i : Fin 2) : fourier.symm x i = frequency.symm (x i) := rfl

def derivativePair (y : H₁) : H := WithLp.toLp 2 fun i => differentiated (y i)

theorem derivativePair_norm (y : H₁) : ‖derivativePair y‖ = ‖derivatives y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (differentiated_norm (y i))

theorem pair_radial (y : H₁) : Radius (fourier (values y)) (derivativePair y) :=
  fun i => transform_radial (y i)

def toGraph : H₁ →ₗ[ℂ] X₁ :=
  Weights.ofRadius (fourier.toLinearEquiv.toLinearMap.comp values) derivativePair pair_radial

theorem toGraph_value (y : H₁) : value (toGraph y) = fourier (values y) := rfl
theorem toGraph_radius (y : H₁) : radius (toGraph y) = derivativePair y := rfl

def isometry : H₁ →ₗᵢ[ℂ] X₁ where
  toLinearMap := toGraph
  norm_map' y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [graph_norm,toGraph_value,fourier.norm_map,toGraph_radius,derivativePair_norm,target_sq]

theorem onto : Function.Surjective isometry := by
  intro x
  have hh (i : Fin 2) : frequency.symm (value x i) ∈ Set.range (Hs.physical zero_le_one) :=
    (Fourier.Normalization.inverse_one _).mpr ((domain_iff _).mp ⟨x,rfl⟩ i)
  choose v hv using hh
  refine ⟨WithLp.toLp 2 v,value_injective ?_⟩
  apply PiLp.ext
  intro i
  change frequency (Hs.physical zero_le_one (v i)) = value x i
  rw [hv,frequency.apply_symm_apply]

def firstFourier : H₁ ≃ₗᵢ[ℂ] X₁ := LinearIsometryEquiv.ofSurjective isometry onto

theorem firstFourier_value (y : H₁) : value (firstFourier y) = fourier (values y) := rfl

theorem firstFourier_norm (y : H₁) : ‖radius (firstFourier y)‖ = ‖derivatives y‖ :=
  derivativePair_norm y

theorem inverse_value (x : X₁) : values (firstFourier.symm x) = fourier.symm (value x) := by
  apply fourier.injective
  rw [← firstFourier_value,firstFourier.apply_symm_apply,fourier.apply_symm_apply]

theorem inverse_norm (x : X₁) : ‖derivatives (firstFourier.symm x)‖ = ‖radius x‖ := by
  rw [← firstFourier_norm,firstFourier.apply_symm_apply]

theorem physical_iff (y : G) :
    y ∈ Set.range values ↔ fourier y ∈ Set.range value := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨firstFourier z,firstFourier_value z⟩
  · rintro ⟨x,hx⟩
    exact ⟨firstFourier.symm x,by rw [inverse_value,hx,fourier.symm_apply_apply]⟩

end Curvature.FIO.Coercivity
