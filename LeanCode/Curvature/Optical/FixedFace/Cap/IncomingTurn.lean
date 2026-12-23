import Curvature.Optical.FixedFace.Ordinary.Slab
import Curvature.Optical.FixedFace.ScreenFrames

/-!
# The rotation of V in the incoming direction

For `st:fd109-1:energy-incoming`. Differentiate `g(V,·) = b dU` along the slices. Since the
Hessian of U on a leaf is symmetric, `∇^E_V V` is dual to `-d_P log b`. On the face `∇^E_L V` is
dual to `κ̄`, so with `B = L-2V` the vector `w_B = ∇^E_B V` is dual to `2ζ-κ-a_P`. Its length is at
most `2|ζ|+|k|+|a|`.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply)
open AngularGeometry.NormalSlab (coefficients_self slice_deriv)
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_reindex)
open Heat.Plane (X)
open Lapse (arrayNorm_injective arrayNorm_smul arrayNorm_two)
open Lapse.Framed (len len_nonneg)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField Smooth)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) {p : ChartPoint}

/-- The Hessian of a slab function on a leaf is symmetric. -/
theorem leaf_hess_symm {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S))
    (hp : p ∈ Lapse.slab S) (u w : ChartSpace) : B.hess f p u w = B.hess f p w u := by
  obtain ⟨t,x⟩ := p
  have ht : t ∈ Icc 0 S := hp.1
  have hg : Chart.IsMetricOn (B.leafMetric t) univ := by
    have h := (B.leaf_riemannian ht).toSmoothMetric.chart_metric
      (chart_mem_maximalAtlas («I» := 𝓘(ℝ,ChartSpace)) (n := ∞) (0:ChartSpace))
    have hc : Atlas.coefficients (chartAt ChartSpace (0:ChartSpace)) (B.leafMetric t) =
        B.leafMetric t := funext fun y => coefficients_self (B.leafMetric t) 0 y
    rw [hc] at h
    exact h
  have hs : ContDiffOn ℝ ∞ (fun y : ChartSpace => f (t,y)) univ :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨ht,mem_univ _⟩
  have he (u w : ChartSpace) : B.hess f (t,x) u w =
      Chart.scalarHessian (B.leafMetric t) (fun y => f (t,y)) x u w := by
    rw [Chart.scalarHessian,Chart.oneFormD_apply,B.slice_dx hf ht,
      (slice_deriv (J := B.times) (E := ChartSpace) (z := (t,x)) ht
        ((B.dx_smooth hf).differentiableOn (by simp) _ hp)).fderiv]
    exact B.hess_apply f (t,x) u w
  rw [he,he]
  exact hg.scalarHessian_symm hs (mem_univ x) _ _

/-! ## The derivative of V along the slices -/

theorem turn_vec (hp : p ∈ Lapse.slab S) (W : ChartPoint) : turn C p W =
    fderivWithin ℝ (V B C.U) (Lapse.slab S) p W + (B.Γ p W (0,V B C.U p)).2 := by
  have h := ((hasFDerivWithinAt_const (0:ℝ) p (Lapse.slab S)).prodMk
    (V_diff C hp).hasFDerivWithinAt).fderivWithin (B.unique p hp)
  rw [turn,Lapse.Fields.derivative,add_apply,h]
  rfl

theorem turn_add (W W' : ChartPoint) (c : ℝ) :
    turn C p (W - c • W') = turn C p W - c • turn C p W' := by
  rw [turn,turn,turn,map_sub,map_smul]
  rfl

theorem turn_orth (hp : p ∈ Lapse.slab S) (W : ChartPoint) :
    B.g p (V B C.U p) (turn C p W) = 0 := by
  have h := (splitting C (mapsTo_id _) differentiableWithinAt_id (B.unique p hp) hp).vec_orth W
  rw [turn_along C (mapsTo_id _) differentiableWithinAt_id (B.unique p hp) hp,
    slab_deriv B.length hp] at h
  exact h

/-- The derivative of `g(V,Z) = b dU(Z)` in any direction. -/
theorem turn_pair (hp : p ∈ Lapse.slab S) (W : ChartPoint) (Z : ChartSpace) :
    B.g p (turn C p W) Z = fderivWithin ℝ (b B C.U) (Lapse.slab S) p W * B.dx C.U p Z +
      b B C.U p * (fderivWithin ℝ (B.dx C.U) (Lapse.slab S) p W Z -
        B.dx C.U p (B.Γ p W (0,Z)).2) := by
  have hz := hasFDerivWithinAt_const (𝕜 := ℝ) Z p (Lapse.slab S)
  have hg : DifferentiableWithinAt ℝ B.g (Lapse.slab S) p := metric_diff (B := B.toFramed) hp
  have hL := ((hg.hasFDerivWithinAt.clm_apply
    (V_diff C hp).hasFDerivWithinAt).clm_apply hz).fderivWithin (B.unique p hp)
  have hb := ((C.b_contDiff p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hd := ((B.dx_smooth C.smooth_U.smooth p hp).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hR := (hb.mul (hd.clm_apply hz)).fderivWithin (B.unique p hp)
  have he : fderivWithin ℝ (fun y => B.g y (V B C.U y) Z) (Lapse.slab S) p =
      fderivWithin ℝ (fun y => b B C.U y * B.dx C.U y Z) (Lapse.slab S) p :=
    fderivWithin_congr (fun y hy => C.V_pair hy Z) (C.V_pair hp Z)
  have h := DFunLike.congr_fun (hL.symm.trans (he.trans hR)) W
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply,
    map_zero,zero_add,smul_apply,smul_eq_mul,slice_compatible hp] at h
  have hv : B.g p (V B C.U p) (B.Γ p W (0,Z)).2 = b B C.U p * B.dx C.U p (B.Γ p W (0,Z)).2 :=
    C.V_pair hp _
  rw [hv] at h
  rw [turn_vec C hp,map_add,add_apply]
  linarith only [h]

theorem turn_slice (hp : p ∈ Lapse.slab S) (Y Z : ChartSpace) : B.g p (turn C p (0,Y)) Z =
    fderivWithin ℝ (b B C.U) (Lapse.slab S) p (0,Y) * B.dx C.U p Z +
      b B C.U p * B.hess C.U p Y Z := by
  rw [turn_pair C hp,B.leaf_gamma hp Y Z,B.hess_apply]

theorem log_b_deriv (hp : p ∈ Lapse.slab S) (Y : ChartSpace) :
    B.dx (fun y => Real.log (b B C.U y)) p Y =
      (b B C.U p)⁻¹ * fderivWithin ℝ (b B C.U) (Lapse.slab S) p (0,Y) := by
  have h := (((C.b_contDiff p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt.log
    (C.b_pos hp).ne').fderivWithin (B.unique p hp)
  exact DFunLike.congr_fun h ((0:ℝ),Y)

/-- `∇^E_V V` is dual to `-d_P log b`. -/
theorem turn_normal (hp : p ∈ Lapse.slab S) {Y : ChartSpace} (hY : B.g p (V B C.U p) Y = 0) :
    B.g p (turn C p (0,V B C.U p)) Y = -B.dx (fun y => Real.log (b B C.U y)) p Y := by
  have hb := (C.b_pos hp).ne'
  have h₁ := turn_slice C hp (V B C.U p) Y
  have h₂ := turn_slice C hp Y (V B C.U p)
  have hY' : b B C.U p * B.dx C.U p Y = 0 := (C.V_pair hp Y).symm.trans hY
  have hV : b B C.U p * B.dx C.U p (V B C.U p) = 1 := (C.V_pair hp _).symm.trans (C.V_unit hp)
  have h₃ : B.g p (turn C p (0,Y)) (V B C.U p) = 0 :=
    (B.symmetric p hp _ _).trans (turn_orth C hp _)
  rw [(mul_eq_zero.mp hY').resolve_left hb,mul_zero,zero_add,
    leaf_hess_symm C.smooth_U.smooth hp] at h₁
  rw [h₃] at h₂
  have h₄ : B.dx C.U p (V B C.U p) = (b B C.U p)⁻¹ := eq_inv_of_mul_eq_one_right hV
  rw [h₄] at h₂
  rw [h₁,log_b_deriv C hp]
  linarith only [h₂]

theorem Lbar_eq (p : ChartPoint) :
    Lbar B C.U p = L B C.U p - (2:ℝ) • ((0,V B C.U p) : ChartPoint) := by
  rw [Lbar,L,two_smul]
  abel

namespace Charts

variable {C} (v : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs
local notation "D" => domain s

/-- `∇^E_L V` is dual to `κ̄` on the face. -/
theorem turn_generator_pair (hz : z ∈ D) (a : Fin 2) :
    B.g (C.faceIn v z) (turn C (C.faceIn v z) (L B C.U (C.faceIn v z))) (screenFrame C v hs z a) =
      C.kappaBar (C.faceIn v z) (screenFrame C v hs z a) := by
  have hf : fderivWithin ℝ (C.faceIn v) D z ((𝓐).generator z) = L B C.U (C.faceIn v z) :=
    C.face_generator v hs hz
  have h : ((0:ℝ),turn C (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) D z ((𝓐).generator z))) =
      (0,slope C v z ((𝓐).sharp z ((𝓐).κBar z))) := (turn_link C v hs hz _).symm.trans
    ((congrArg (dι (C.face v z)) ((𝓐).normal_generator_eq hz)).trans (C.cylinder_lift v hs hz _))
  rw [hf] at h
  rw [(Prod.mk.inj h).2,screenFrame,slope_metric C v hs hz,C.plane_metric v hs hz,
    (𝓐).sharp_κBar hz]
  exact C.cylinder_κBar v hs hz _

/-- The vector `w_B = ∇^E_B V` is dual to `2ζ-κ-a_P` on the face. -/
theorem incoming_turn_pair (hz : z ∈ D) (a : Fin 2) : B.g (C.faceIn v z)
    (turn C (C.faceIn v z) (Lbar B C.U (C.faceIn v z))) (screenFrame C v hs z a) =
      2 * C.zeta (C.faceIn v z) (screenFrame C v hs z a) -
        C.kappa (C.faceIn v z) (screenFrame C v hs z a) -
          acceleration B (C.faceIn v z) (screenFrame C v hs z a) := by
  have hp := C.face_mem v hs hz
  rw [Lbar_eq C,turn_add,map_sub,map_smul,sub_apply,smul_apply,turn_generator_pair v hs hz a,
    turn_normal C hp ((screenFrame_pair C v hs hz).normal a),zeta,kappaBar,sub_apply,add_apply,
    smul_eq_mul]
  ring

set_option maxRecDepth 4000 in
/-- The length of a screen tensor of rank one on the face in the screen frame. -/
theorem rankOne_length (hz : z ∈ D) (R : ChartPoint → ChartSpace [×1]→L[ℝ] ℝ) :
    (𝓗).length (C.faceField v R) z =
      arrayNorm fun a : Fin 2 => R (C.faceIn v z) fun _ => screenFrame C v hs z a := by
  have h (I : Fin 1 → Fin 2) : form (C.faceField v R z) ((𝓐).axes z ∘ I) =
      R (C.faceIn v z) fun _ => screenFrame C v hs z (I 0) := by
    rw [C.form_faceField v]
    exact congrArg (R (C.faceIn v z)) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  have h' := norm_array (H := 𝓗) (C.plane_axes v hs hz) (C.faceField v R z)
  simp only [h] at h'
  exact h'.trans (arrayNorm_reindex (Equiv.funUnique (Fin 1) (Fin 2))
    fun a : Fin 2 => R (C.faceIn v z) fun _ => screenFrame C v hs z a)

/-- The length of a screen covector on the face in the screen frame. -/
theorem covector_length (hz : z ∈ D) (α : ChartPoint → ChartSpace →L[ℝ] ℝ) :
    (𝓗).length (C.faceField v fun p => one (α p)) z =
      arrayNorm fun a : Fin 2 => α (C.faceIn v z) (screenFrame C v hs z a) :=
  rankOne_length v hs hz fun p => one (α p)

set_option maxRecDepth 4000 in
/-- The length of `w_B` is at most `2|ζ|+|k|+|a|`. -/
theorem incoming_turn_length (hz : z ∈ D) :
    length B (C.faceIn v z) (turn C (C.faceIn v z) (Lbar B C.U (C.faceIn v z))) ≤
      2 * (𝓗).length (C.faceField v fun p => one (C.zeta p)) z + C.fieldSize v z := by
  have hp := C.face_mem v hs hz
  have hN := face_splitting C v hs hz
  set w := turn C (C.faceIn v z) (Lbar B C.U (C.faceIn v z))
  have h₁ : length B (C.faceIn v z) w = arrayNorm fun a : Fin 2 =>
      2 * C.zeta (C.faceIn v z) (screenFrame C v hs z a) -
        (C.kappa (C.faceIn v z) (screenFrame C v hs z a) +
          acceleration B (C.faceIn v z) (screenFrame C v hs z a)) := by
    have h := (C.screenTriple_ortho v hs hz).square (by simp) (hN.symm z hz) w
    rw [Fin.sum_univ_succ (n := 2)] at h
    have h₀ : B.g (C.faceIn v z) (C.screenTriple v hs z 0) w = 0 := turn_orth C hp _
    rw [h₀,zero_pow two_ne_zero,zero_add] at h
    rw [length,h]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) ?_)
    refine (hN.symm z hz _ _).trans ((incoming_turn_pair v hs hz a).trans ?_)
    ring
  have h₃ : arrayNorm (fun a : Fin 2 => C.kappa (C.faceIn v z) (screenFrame C v hs z a)) ≤
      len (secondEntries B) (C.faceIn v z) := by
    rw [← C.second_triple v hs hz]
    exact arrayNorm_injective (φ := fun i : Fin 2 => ((0 : Fin 3),i.succ))
      (fun a b h => Fin.succ_injective _ (Prod.mk.inj h).2) fun p : Fin 3 × Fin 3 =>
        B.product.k (C.faceIn v z) (C.screenTriple v hs z p.1) (C.screenTriple v hs z p.2)
  have h₄ : arrayNorm (fun a : Fin 2 => acceleration B (C.faceIn v z) (screenFrame C v hs z a)) ≤
      len B.aa (C.faceIn v z) := by
    rw [← C.log_triple v hs hz]
    exact arrayNorm_injective (Fin.succ_injective 2) fun i =>
      acceleration B (C.faceIn v z) (C.screenTriple v hs z i)
  rw [h₁,covector_length v hs hz,fieldSize]
  refine (arrayNorm_two _ _).trans (add_le_add ?_ ?_)
  · rw [arrayNorm_smul,abs_two]
  · exact (Lapse.arrayNorm_sum _ _).trans (add_le_add h₃ h₄)

end Charts
end Curvature.Optical.FixedFace
