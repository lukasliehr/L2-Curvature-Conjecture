import Curvature.Optical.Buffer.MixedAngular
import Curvature.Optical.Lapse.FixedExterior.Slice

/-!
# Spatial derivatives of the round differential

For `st:angular:faces`. The mixed jets `∂_x^γ∇_ω^dF` of the exterior phase estimates are compared
with the derivatives in Lemma `st:lapse:fixed-exterior:bound`. For `d = 1` the restriction to the
tangent plane is the spatial derivative of the round differential, and its operator norm is at most
the round covector length. For `d = 0` the length is the one of the spatial derivative.
-/

open Set Manifold
open scoped ContDiff InnerProductSpace Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Exterior.RoundJets (joint length)
open Initial.CapArea (Frame)
open Initial.Cap.Outer (lift)
open Mixed (derivs derivs_axis)
open Optical.Lapse.FixedExterior
open Sobolev (MultiIndex axis)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : Sphere} {O : Set Space}
    {F : Space × Sphere → E} {x : Space}

variable (E θ) in
/-- The restriction of a tensor with one angular slot to the tangent plane. -/
def planeSlot : (Space [×1]→L[ℝ] E) →L[ℝ] (planeAt θ →L[ℝ] E) :=
  let c : (Space [×1]→L[ℝ] E) →L[ℝ] (Space →L[ℝ] E) :=
    (continuousMultilinearCurryFin1 ℝ Space E).toContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearMap.precomp E (planeAt θ).subtypeL).comp c

theorem planeSlot_apply (T : Space [×1]→L[ℝ] E) (v : planeAt θ) :
    planeSlot E θ T v = T fun _ => (v : Space) := by
  change T _ = _
  congr 1

/-- The operator norm on the tangent plane is at most the round square sum. -/
theorem planeSlot_le (T : Space [×1]→L[ℝ] E) (b : Frame θ) : ‖planeSlot E θ T‖ ≤ length b T := by
  have hl : length b T = √(∑ a : Fin 2, ‖planeSlot E θ T (b a)‖ ^ 2) := by
    rw [length,← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
    rw [planeSlot_apply]
    rfl
  rw [hl]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  have h1 : planeSlot E θ T v = ∑ a, ⟪b a,v⟫_ℝ • planeSlot E θ T (b a) := by
    conv_lhs => rw [← b.sum_repr v,map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul,b.repr_apply_apply]
  have h2 : ‖v‖ = √(∑ a, |⟪b a,v⟫_ℝ| ^ 2) := by
    rw [← b.repr.norm_map v,EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
    rw [b.repr_apply_apply,Real.norm_eq_abs]
  rw [h1,h2]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_congr rfl fun a _ => ?_).trans_le
    ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => |⟪b a,v⟫_ℝ|)
      fun a => ‖planeSlot E θ T (b a)‖).trans_eq (mul_comm _ _))
  rw [norm_smul,Real.norm_eq_abs]

/-- A jointly smooth function has smooth angular restrictions. -/
theorem jointOn_sphere (hF : JointOn O F) (hx : x ∈ O) (θ : Sphere) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ (fun ν => F (x,ν)) θ :=
  ((ContMDiffOn.comp (g := F) (f := fun ν : Sphere => (x,ν)) hF
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun _ _ => ⟨hx,mem_univ _⟩).contMDiffAt Filter.univ_mem)

/-- The spatial derivatives of the round differential are the mixed jets with one angular slot. -/
theorem derivs_angularD (ho : IsOpen O) (hF : JointOn O F) (hx : x ∈ O) (θ : Sphere)
    (γ : MultiIndex 3) : derivs axis γ (fun y => angularD (fun ν => F (y,ν)) θ) x =
      planeSlot E θ (Exterior.RoundJets.mixed F γ 1 x θ) := by
  have h0 := ne_zero_of_mem_unit_sphere θ
  have hs : ContDiffOn ℝ ∞ (fun y => joint F 1 (y,θ.val)) O :=
    (Exterior.RoundJets.joint_smooth (ho.prod isClosed_singleton.isOpen_compl)
      (jointOn_iff.mp hF) 1).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ h => ⟨h,h0⟩
  have he : EqOn (fun y => angularD (fun ν => F (y,ν)) θ)
      (fun y => planeSlot E θ (joint F 1 (y,θ.val))) O := fun y hy =>
    ContinuousLinearMap.ext fun v => by
      rw [planeSlot_apply]
      exact (Optical.Buffer.roundJet_one (jointOn_sphere hF hy θ) v rfl).symm
  rw [derivs_axis,Exterior.RoundJets.mixed,words_congr ho he _ hx]
  exact words_map (F := planeAt θ →L[ℝ] E) ho
    (hs.of_le (m := (Sobolev.coordinateDirections γ).length) (by exact_mod_cast le_top))
      (planeSlot E θ) le_rfl hx

/-- Without angular derivatives the length of a mixed jet is the one of the spatial derivative. -/
theorem length_spatial (ho : IsOpen O) (hF : JointOn O F) (hx : x ∈ O) (b : Frame θ)
    (γ : MultiIndex 3) : length b (Exterior.RoundJets.mixed F γ 0 x θ) =
      ‖derivs axis γ (fun y => F (y,θ)) x‖ := by
  rw [derivs_axis]
  exact Optical.Buffer.mixed_cartesian ho (jointOn_iff.mp hF) hx γ b

/-- The operator norm of the derivatives of the round differential is at most the round length. -/
theorem derivs_angularD_le (ho : IsOpen O) (hF : JointOn O F) (hx : x ∈ O) (b : Frame θ)
    (γ : MultiIndex 3) : ‖derivs axis γ (fun y => angularD (fun ν => F (y,ν)) θ) x‖ ≤
      length b (Exterior.RoundJets.mixed F γ 1 x θ) := by
  rw [derivs_angularD ho hF hx θ γ]
  exact planeSlot_le _ b

end Curvature.Aggregation
