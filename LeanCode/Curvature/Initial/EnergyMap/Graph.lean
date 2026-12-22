import Curvature.Initial.EnergyMap.Order

/-!
# The order-two energy space

Lemma `st:fd091-1:energy`. Store the base energy and two separate
weak gradient classes. The norm is exactly the sum of the four
spatial norms. Completeness follows by the two-sided comparison
with the first-order Hilbert pair.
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

abbrev DerivativePair := WithLp 1 (Gradients ℂ × Gradients ℂ)

def derivativePair : H₁ →ₗ[ℂ] DerivativePair where
  toFun y := WithLp.toLp 1 (derivatives y 0,derivatives y 1)
  map_add' x y := by
    apply WithLp.ofLp_injective 1
    simp only [map_add,WithLp.ofLp_add]
    rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective 1
    simp only [map_smul,WithLp.ofLp_smul,RingHom.id_apply]
    rfl

theorem derivative_norm (y : H₁) :
    ‖derivativePair y‖ = ‖derivatives y 0‖ + ‖derivatives y 1‖ := WithLp.prod_norm_eq_of_L1 _

theorem derivative_lower (y : H₁) : ‖derivatives y‖ ≤ ‖derivativePair y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [derivative_norm,FIO.pair_norm]
  nlinarith [mul_nonneg (norm_nonneg (derivatives y 0)) (norm_nonneg (derivatives y 1))]

theorem derivative_upper (y : H₁) : ‖derivativePair y‖ ≤ √2 * ‖derivatives y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),derivative_norm,FIO.pair_norm]
  nlinarith [sq_nonneg (‖derivatives y 0‖ - ‖derivatives y 1‖)]

abbrev Full := WithLp 1 (Energy × DerivativePair)

def graph : H₁ →ₗ[ℂ] Full where
  toFun y := WithLp.toLp 1 (J₁.symm (values y),derivativePair y)
  map_add' x y := by
    apply WithLp.ofLp_injective 1
    exact Prod.ext (by rw [map_add,map_add]; rfl) (map_add derivativePair x y)
  map_smul' c x := by
    apply WithLp.ofLp_injective 1
    exact Prod.ext (by rw [map_smul,map_smul]; rfl) (map_smul derivativePair c x)

theorem values_injective : Function.Injective values := by
  intro x y he
  exact PiLp.ext fun i => Hs.physical_injective zero_le_one (congrArg (· i) he)

theorem graph_injective : Function.Injective graph := by
  intro y u he
  exact values_injective (J₁.symm.injective (congrArg (fun z : Full => z.fst) he))

def E₂ := LinearMap.range graph

def linear : H₁ ≃ₗ[ℂ] E₂ := LinearEquiv.ofInjective graph graph_injective

def base : E₂ →L[ℂ] Energy := (WithLp.fstL 1 ℂ Energy DerivativePair).comp E₂.subtypeL

def order : E₂ →L[ℂ] DerivativePair := (WithLp.sndL 1 ℂ Energy DerivativePair).comp E₂.subtypeL

theorem norm_graph (z : E₂) : ‖z‖ = ‖base z‖ + ‖order z‖ := WithLp.prod_norm_eq_of_L1 z.val

theorem linear_value (y : H₁) : J₁ (base (linear y)) = values y :=
  J₁.apply_symm_apply _

theorem linear_order (y : H₁) : order (linear y) = derivativePair y := rfl

theorem linear_lower (y : H₁) : ‖y‖ ≤ ‖linear y‖ := by
  rw [norm_graph,linear_order]
  refine le_trans (b := ‖values y‖ + ‖derivatives y‖) ?_
    (add_le_add (by rw [← linear_value]; exact J₁_le _) (derivative_lower y))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Inversion.target_sq]
  nlinarith [mul_nonneg (norm_nonneg (values y)) (norm_nonneg (derivatives y))]

theorem linear_upper (y : H₁) : ‖linear y‖ ≤ 2 * ‖y‖ := by
  rw [norm_graph,linear_order]
  have h := le_J₁ (base (linear y))
  rw [linear_value] at h
  refine (add_le_add h (derivative_upper y)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [← mul_add,mul_pow,Real.sq_sqrt (by norm_num),mul_pow,Inversion.target_sq]
  nlinarith [sq_nonneg (‖values y‖ - ‖derivatives y‖)]

def realize : H₁ ≃L[ℂ] E₂ :=
  linear.toContinuousLinearEquivOfBounds 2 1 linear_upper fun z => by
    simpa only [linear.apply_symm_apply,one_mul] using linear_lower (linear.symm z)

instance complete : CompleteSpace E₂ :=
  (completeSpace_congr (e := realize.toLinearEquiv.toEquiv) realize.isUniformEmbedding).mp inferInstance

theorem realize_value (y : H₁) : J₁ (base (realize y)) = values y := linear_value y
theorem realize_order (y : H₁) : order (realize y) = derivativePair y := rfl

theorem first_value (z : E₂) : values (realize.symm z) = J₁ (base z) := by
  rw [← realize_value,realize.apply_symm_apply]

theorem first_order (z : E₂) : derivativePair (realize.symm z) = order z := by
  rw [← realize_order,realize.apply_symm_apply]

theorem base_injective : Function.Injective base := by
  intro z w he
  apply realize.symm.injective
  apply values_injective
  rw [first_value,first_value,he]

theorem intersection (z : Energy) : z ∈ range base ↔ FiniteOrder z := by
  rw [← domain]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,first_value w⟩
  rintro ⟨y,hy⟩
  exact ⟨realize y,J₁.injective ((realize_value y).trans hy)⟩

end Curvature.Initial.EnergyMap
