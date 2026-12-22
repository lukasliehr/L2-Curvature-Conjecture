import Curvature.Initial.LapseBridge.Intrinsic

/-!
# The scalar divergence-form equation on the prefix
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ContDiff Topology Real InnerProductSpace Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LapseBridge
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed slope strip labels)
open RicciCoordinates (Mat form)
open Continuity (times box Incoming)
open Local (rotate)
open BranchEnergy (Scalar spatial)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

theorem flux_eq (i : Fin 2) (s : ℝ) :
    BranchEnergy.flux (K H) (p H) i s = principal H i s - spatial i (p H s) := by
  funext y
  simp only [BranchEnergy.flux,K,principal,sub_mul,Finset.sum_sub_distrib,
    Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Pi.sub_apply]

variable {s : ℝ} (hs : s ∈ times b) (y : Plane)

include hs

theorem principal_smooth (i : Fin 2) : ContDiff ℝ ∞ (principal H i s) :=
  ContDiff.sum fun j _ => (slice_smooth H (smooth_A H i j) (before H hs)).mul
    (BranchEnergy.smooth_spatial j (slice_smooth H (smooth_p H) (before H hs)))

theorem raised_smooth (i : Fin 2) : ContDiff ℝ ∞ (raised H i s) :=
  ContDiff.sum fun j _ => (slice_smooth H (smooth_A H i j) (before H hs)).mul
    (slice_smooth H (smooth_J H j) (before H hs))

theorem divergence_eq (Y : Fin 2 → Scalar) (hY : ∀ i, ContDiff ℝ ∞ (Y i s)) :
    (ρ H s y)⁻¹ * divergence H Y s y =
      (∑ i, spatial i (Y i s) y) +
      (∑ i, spatial i (fun z => Real.log (ρ H s z)) y * Y i s y) := by
  have hd := (slice_smooth H (smooth_ρ H) (before H hs)).differentiable (by simp) y
  have hρ := (ρ_pos H s y).ne'
  rw [divergence,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := (hY i).differentiable (by simp) y
  simp only [spatial,fderiv_fun_mul hd hi,(hd.hasFDerivAt.log hρ).fderiv,
    add_apply,smul_apply,smul_eq_mul]
  field_simp

theorem flux_derivative (i : Fin 2) :
    spatial i (BranchEnergy.flux (K H) (p H) i s + F H i s) y =
      spatial i (principal H i s) y - spatial i (spatial i (p H s)) y +
      (spatial i (a H s) y * raised H i s y + a H s y * spatial i (raised H i s) y) := by
  have ha := (slice_smooth H (smooth_a H) (before H hs)).differentiable (by simp) y
  have hv := (raised_smooth H hs i).differentiable (by simp) y
  have hu := (principal_smooth H hs i).differentiable (by simp) y
  have hw := (BranchEnergy.smooth_spatial i
    (slice_smooth H (smooth_p H) (before H hs))).differentiable (by simp) y
  rw [flux_eq,show F H i s = a H s * raised H i s from rfl,spatial,fderiv_add (hu.sub hw)
    (ha.mul hv),fderiv_sub hu hw,fderiv_mul ha hv,add_apply,sub_apply,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  unfold spatial
  ring

omit hs in
theorem classical : BranchEnergy.Classical b (p H) (q H) (G H) (F H) (K H) := by
  intro t ht z
  have he := intrinsic H ht z
  rw [divergence_eq H ht z _ (principal_smooth H ht),divergence_eq H ht z _ (raised_smooth H ht)] at he
  change _ - _ = _ + ((∑ i, spatial i (fun u => Real.log (ρ H t u)) z * principal H i t z) -
    (∑ i, β H i t z * spatial i (p H t) z) +
    (∑ i, (a H t z * spatial i (fun u => Real.log (ρ H t u)) z - spatial i (a H t) z) *
      raised H i t z) + a H t z * (h₁ H t z + FD H t z))
  simp only [flux_derivative H ht z,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_assoc,← Finset.mul_sum] at he ⊢
  linear_combination he

end Curvature.Initial.LapseBridge
