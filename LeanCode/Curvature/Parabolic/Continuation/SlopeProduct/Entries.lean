import Curvature.Parabolic.Continuation.SlopeProduct.Word

/-!
# Plancherel for each ordered derivative of the slope

Use the real representative for the spatial integrals and the
complexified class for Plancherel in `st:strip:slope-product`.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Continuation.SlopeProduct
open Graph (Plane)
open Sobolev (Hs L2Class Complexified classicalGradient)
open Ordered (directions Word)
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {r : Plane → ℝ} {u : H 9} {j : ℕ}

def spatialSq (a : Word j) (i : Fin 2) (r : Plane → ℝ) (x : Plane) := ‖entry a i r x‖^2

def frequencySq (a : Word j) (i : Fin 2) (u : H 9) (ξ : Plane) :=
  ‖sym a i ξ‖^2 * ‖u.val.frequency ξ‖^2

theorem entry_data (hr : ContDiff ℝ ∞ r) (hu : ∀ x, rep u x = r x) (hj : j ≤ 6)
    (a : Word j) (i : Fin 2) :
    (∃ B : ℝ, ∀ x, spatialSq a i r x ≤ B) ∧ Integrable (spatialSq a i r) ∧
      Integrable (frequencySq a i u) ∧
      (∫ x, spatialSq a i r x) = ∫ ξ, frequencySq a i u ξ := by
  obtain ⟨v,hv,hω⟩ := realization hr hu hj a i
  have hs : ((2:ℕ):ℝ)/2 < 2 := by norm_num
  have hs' : (0:ℝ) ≤ 2 := by norm_num
  let V := Hs.physical hs' v.val
  let F := (𝓕 V : L2Class 2 (Complexified ℝ))
  have hx : spatialSq a i r =ᵐ[volume] fun x => ‖V x‖^2 := by
    filter_upwards [Hs.realRepresentative_ae hs v hs',Hs.realPhysical_embed hs' v] with x h₁ h₂
    unfold spatialSq V
    rw [← hv,h₁,← h₂,LinearIsometry.norm_map]
  have hξ : (fun ξ => ‖F ξ‖^2) =ᵐ[volume] frequencySq a i u := by
    filter_upwards [Hs.fourier_physical hs' v.val,hω] with ξ h₁ h₂
    unfold F V frequencySq
    rw [h₁,h₂,norm_smul,mul_pow]
  refine ⟨⟨((Sobolev.embeddingConstant 2 2).toReal * ‖v‖)^2,fun x => ?_⟩,
    (Sobolev.l2_sq_integrable V).congr hx.symm,(Sobolev.l2_sq_integrable F).congr hξ,?_⟩
  · rw [spatialSq,← hv]
    exact pow_le_pow_left₀ (norm_nonneg _) (Hs.realRepresentative_bound hs v x) 2
  · rw [integral_congr_ae hx,← integral_congr_ae hξ,← Sobolev.l2_norm_sq,← Sobolev.l2_norm_sq]
    unfold F
    rw [Lp.norm_fourier_eq]

theorem size_sq (j : ℕ) (r : Plane → ℝ) (x : Plane) :
    Ordered.size j (classicalGradient r) x ^ 2 =
      ∑ a : Word j, ∑ i, spatialSq a i r x := by
  rw [Ordered.size,Ordered.size_sq]
  exact Finset.sum_congr rfl fun _ _ => PiLp.norm_sq_eq_of_L2 _ _

end Curvature.Parabolic.Continuation.SlopeProduct
