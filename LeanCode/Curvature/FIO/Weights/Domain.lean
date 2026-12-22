import Curvature.FIO.Weights.Core

/-!
# Multiplication by one plus the frequency radius

Lemma 26.6 (`fio:weights`). On the existing first-order graph,
the sum of the two coordinates is bounded below. Its range is
closed and contains the ordinary punctured core. The inverse
therefore acts on the entire base space. Its two coordinates are
multiplication by the reciprocal weight and its complement.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO.Weights
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open Spectral (joint joint_ae)
open Sobolev (l2_norm_sq l2_sq_integrable)

private theorem scalar_le {f g h : Scalar}
    (hr : ∀ᵐ ξ ∂volume, g ξ = ‖ξ‖ • f ξ)
    (hj : ∀ᵐ ξ ∂volume, h ξ = (1 + ‖ξ‖) • f ξ) :
    ‖f‖^2 + ‖g‖^2 ≤ ‖h‖^2 := by
  rw [l2_norm_sq,l2_norm_sq,l2_norm_sq,← integral_add (l2_sq_integrable f) (l2_sq_integrable g)]
  refine integral_mono_ae ((l2_sq_integrable f).add (l2_sq_integrable g)) (l2_sq_integrable h) ?_
  filter_upwards [hj,hr] with ξ he hs
  rw [he,hs,norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖)]
  nlinarith only [mul_nonneg (norm_nonneg ξ) (sq_nonneg ‖f ξ‖)]

theorem graph_le (h : X₁) : ‖h‖ ≤ ‖joint h‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [graph_norm,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => scalar_le (radius_ae h i) (joint_ae h i)

theorem joint_sq_le (h : X₁) : ‖joint h‖^2 ≤ 2 * ‖h‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (Spectral.graph_comparison h).1 2).trans ?_
  rw [graph_norm]
  nlinarith only [sq_nonneg (‖value h‖ - ‖radius h‖)]

theorem joint_bijective : Function.Bijective joint := by
  have hh (h : X₁) : ‖h‖ ≤ 1 * ‖joint h‖ := (graph_le h).trans_eq (one_mul _).symm
  have hc := OperatorBackground.closed_range (𝕜 := ℂ) joint zero_le_one hh
  have hi : Function.Injective joint := by
    intro x y he
    have hu := graph_le (x-y)
    rw [map_sub,he,sub_self,norm_zero] at hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hu)
  exact ⟨hi,fun y => weightedCore_dense.induction_on y hc (fun h => ⟨graph h,rfl⟩)⟩

def weight : X₁ ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofBijective joint (LinearMap.ker_eq_bot.mpr joint_bijective.1)
    (LinearMap.range_eq_top.mpr joint_bijective.2)

theorem weight_apply (h : X₁) : weight h = value h + radius h := rfl

theorem weight_core (h : Core) : weight (graph h) = weightedCore h := rfl

theorem weight_ae (h : X₁) (i : Fin 2) :
    ⇑(weight h i) =ᵐ[volume] fun ξ => (1 + ‖ξ‖) • value h i ξ :=
  joint_ae h i

def U : H →L[ℂ] H := value.comp weight.symm.toContinuousLinearMap

def V : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - U

theorem U_apply (y : H) : U y = value (weight.symm y) := rfl

theorem V_apply (y : H) : V y = radius (weight.symm y) := by
  change y - value (weight.symm y) = _
  rw [sub_eq_iff_eq_add',← weight_apply,weight.apply_symm_apply]

theorem U_ae (y : H) (i : Fin 2) :
    ⇑(U y i) =ᵐ[volume] fun ξ => (1 + ‖ξ‖)⁻¹ • y i ξ := by
  have h := weight_ae (weight.symm y) i
  rw [weight.apply_symm_apply] at h
  filter_upwards [h] with ξ he
  rw [U_apply,he,inv_smul_smul₀ (by positivity : 1 + ‖ξ‖ ≠ 0)]

theorem V_radius (y : H) : Radius (U y) (V y) := by
  rw [U_apply,V_apply]
  exact radius_ae _

theorem U_weight (h : X₁) : U (weight h) = value h := by rw [U_apply,weight.symm_apply_apply]
theorem V_weight (h : X₁) : V (weight h) = radius h := by rw [V_apply,weight.symm_apply_apply]

theorem U_le (y : H) : ‖U y‖ ≤ ‖y‖ :=
  (Spectral.value_le (weight.symm y)).trans_eq (congrArg norm (weight.apply_symm_apply y))

theorem V_le (y : H) : ‖V y‖ ≤ ‖y‖ := by
  rw [V_apply]
  exact (Spectral.radius_le (weight.symm y)).trans_eq (congrArg norm (weight.apply_symm_apply y))

theorem range_U : Set.range U = Set.range value := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨weight.symm x,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨weight h,U_weight h⟩

theorem U_core (h : Core) : U (base h) ∈ Set.range base := by
  obtain ⟨B,hB⟩ := (mem_base _).mp (show base h ∈ Set.range base from mem_range_self h)
  refine (mem_base _).mpr ⟨B,fun i => ?_⟩
  filter_upwards [U_ae (base h) i,hB i] with ξ he hb ho
  rw [he,hb ho,smul_zero]

theorem graph_iff (h k : H) : Radius h k ↔ V h = U k := by
  constructor
  · intro hk
    let x : X₁ := ⟨WithLp.toLp 2 (h,k),hk⟩
    have hu : U (h+k) = h := U_weight x
    rw [map_add] at hu
    change h - U h = U k
    exact sub_eq_iff_eq_add'.mpr hu.symm
  · intro he
    have hu : U (h+k) = h := by
      rw [map_add,← he]
      exact add_sub_cancel ..
    have hv : V (h+k) = k := by
      change h+k - U (h+k) = _
      rw [hu,add_sub_cancel_left]
    have hr := V_radius (h+k)
    rwa [hu,hv] at hr

end Curvature.FIO.Weights
