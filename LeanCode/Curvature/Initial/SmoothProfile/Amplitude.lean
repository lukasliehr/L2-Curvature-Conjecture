import Curvature.Initial.SmoothProfile.Inputs
import Curvature.Initial.SmoothProfile.Control

/-!
# Composition with the profile

The background is differentiated on the sphere and the angular
remainder is differentiated in space at a fixed frame. For profiles
of index one the background and its differential both vanish.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open AngularChain (d)
local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

variable {P : Parameters} {ε K : ℝ} (D : Input P ε) (W : Word) (w : Sphere)
    (x : Space) (i : Fin 2)

theorem amplitude_smooth : ContMDiff A 𝓘(ℝ,ℝ) ∞ (W.amplitude D plus) := by
  obtain ⟨_,h⟩ := control W
  rintro ⟨x,w⟩
  exact (h.smooth _ (D.state_mem plus w x)).contMDiffAt.comp _ (D.state_smooth plus _)

theorem spatial_smooth : ContDiff ℝ ∞ (spatial D W w) :=
  ((amplitude_smooth D W).comp (contMDiff_id.prodMk contMDiff_const)).contDiff

theorem background_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ W.background := by
  obtain ⟨_,h⟩ := control W
  intro w
  exact (h.smooth _ (State.flat_mem w)).contMDiffAt.comp _ (flat_smooth w)

theorem off (hx : 3/2 ≤ ‖x‖) : remainder D W x w = 0 :=
  sub_eq_zero.mpr (W.exterior D plus hx w)

theorem dr_off (hx : 3/2 ≤ ‖x‖) : dr D W w x = 0 := by
  apply PiLp.ext
  intro j
  change d (remainder D W x) w (frame w j) = 0
  rw [funext (fun z => off D W z x hx),angular_const]

theorem dr_smooth : ContDiff ℝ ∞ (dr D W w) :=
  (contDiff_piLp 2).mpr fun j =>
    angular_smooth ((amplitude_smooth D W).sub ((background_smooth W).comp contMDiff_snd))
      w (frame w j)

theorem derivative_formula {F : Sphere → State} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,State) ∞ F)
    (hm : F w ∈ State.B) : d (W.value ∘ F) w (frame w i) =
      fderiv ℝ W.value (F w) (d F w (frame w i)) := by
  obtain ⟨_,h⟩ := control W
  have hh := (AngularChain.extension (hf w)).differentiableAt (by simp)
  have he : DifferentiableAt ℝ W.value ((F ∘ Coercivity.radial) w.val) := by
    simp only [Function.comp_apply,Coercivity.radial_unit]
    exact h.diff hm
  have hd := DFunLike.congr_fun (he.hasFDerivAt.comp w.val hh.hasFDerivAt).fderiv (frame w i).val
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,Coercivity.radial_unit] at hd
  exact hd

theorem d_background :
    d W.background w (frame w i) = fderiv ℝ W.value (State.flat w) (Y₀ w i) :=
  derivative_formula W w i flat_smooth (State.flat_mem w)

theorem dr_formula :
    dr D W w x i = fderiv ℝ W.value (Z D w x) (Y D w x i) - d W.background w (frame w i) := by
  have ha : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun z => W.amplitude D plus (x,z)) :=
    (amplitude_smooth D W).comp (contMDiff_const.prodMk contMDiff_id)
  change d (fun z => W.amplitude D plus (x,z) - W.background z) w _ = _
  rw [angular_sub (ha w) (background_smooth W w)]
  exact congrArg (· - _) (derivative_formula W w i (Z_angular D x) (Z_mem D w x))

theorem two_slots {M : ℝ} {a : Fin 2 → ℝ} (ha : ∀ j, ‖a j‖ ≤ M) :
    √(∑ j, (a j)^2) ≤ 2*M := by
  have hm := (norm_nonneg _).trans (ha 0)
  rw [Fin.sum_univ_two]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h (j : Fin 2) : a j ^ 2 ≤ M^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
  nlinarith [h 0,h 1]

def lowCost (C K : ℝ) := K * (2*PacketSobolev.cost C + C)
def angularCost (C K : ℝ) := 2 * (K * (2*C) + lowCost C K * 2)

namespace Control
variable {W} (h : Control W.value State.B K)
include h

theorem low :
    ‖remainder D W x w‖ ≤ lowCost P.C K * ε :=
  (h.increment (Z_mem D w x) (State.flat_mem w)).trans
    ((mul_le_mul_of_nonneg_left (error_cost D w x) h.pos.le).trans_eq (by unfold lowCost; ring))

include D in
theorem background :
    ‖W.background w‖ + backgroundSize W w ≤ 5*K * W.V ε := by
  have hv := (W.size D.small).1
  by_cases he : W.index = 1
  · have hb := funext (W.background_zero he)
    have hh := D.size.1.trans_le hv
    have := h.pos
    simp only [backgroundSize,hb,angular_const,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,Finset.sum_const_zero,Real.sqrt_zero,add_zero]
    positivity
  have hz : W.index = 0 := by
    revert he
    generalize W.index = j
    fin_cases j <;> simp
  rw [Word.V,Bounds.V,hz,Fin.val_zero,pow_zero,mul_one]
  have hi (j : Fin 2) : ‖d W.background w (frame w j)‖ ≤ K*2 := by
    rw [d_background]
    exact (h.first_apply (State.flat_mem w) _).trans
      (mul_le_mul_of_nonneg_left (Y₀_norm w j) h.pos.le)
  exact (add_le_add (h.value _ (State.flat_mem w)) (two_slots hi)).trans_eq (by ring)

theorem angular :
    ‖dr D W w x‖ ≤ angularCost P.C K * ε := by
  have hi (j : Fin 2) : ‖dr D W w x j‖ ≤ K * (2*P.C*ε) + lowCost P.C K * ε * 2 := by
    let L := fderiv ℝ W.value (Z D w x)
    let L₀ := fderiv ℝ W.value (State.flat w)
    have he : dr D W w x j = L (Y D w x j - Y₀ w j) + (L - L₀) (Y₀ w j) := by
      rw [dr_formula,d_background,map_sub,sub_apply]
      unfold L L₀
      abel
    rw [he]
    refine (norm_add_le ..).trans (add_le_add ((h.first_apply (Z_mem D w x) _).trans
      (mul_le_mul_of_nonneg_left (Y_cost D w x j) h.pos.le)) ?_)
    have hd : ‖L - L₀‖ ≤ lowCost P.C K * ε :=
      (h.increment' (Z_mem D w x) (State.flat_mem w)).trans
        ((mul_le_mul_of_nonneg_left (error_cost D w x) h.pos.le).trans_eq (by unfold lowCost; ring))
    exact ((L-L₀).le_opNorm _).trans (mul_le_mul hd (Y₀_norm w j) (norm_nonneg _)
      ((norm_nonneg (L-L₀)).trans hd))
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  exact (two_slots hi).trans_eq (by unfold angularCost; ring)

theorem derivative :
    ‖fderiv ℝ (spatial D W w) x‖ ≤ K * ‖fderiv ℝ (Z D w) x‖ := by
  have hd := (Z_spatial D w).differentiable (by simp) x
  change ‖fderiv ℝ (W.value ∘ Z D w) x‖ ≤ _
  rw [fderiv_comp _ (h.diff (Z_mem D w x)) hd]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_right (h.first _ (Z_mem D w x)) (norm_nonneg _))

theorem mixed_slot : ‖fderiv ℝ (fun y => dr D W w y i) x‖ ≤
    K * (‖fderiv ℝ (D.angularLapse w) x‖ + ‖fderiv ℝ (D.angularError w) x‖) +
    K * ‖fderiv ℝ (Z D w) x‖ * 3 := by
  simp_rw [dr_formula]
  rw [fderiv_sub_const]
  exact (h.mixed (Z_mem D w x) ((Z_spatial D w).differentiable (by simp) x)
    ((Y_spatial D w i).differentiable (by simp) x)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (dY_bound D w x i) h.pos.le)
      (mul_le_mul_of_nonneg_left (Y_le D w x i) (mul_nonneg h.pos.le (norm_nonneg _))))

end Control
end Curvature.Initial.SmoothProfile
