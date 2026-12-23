import Curvature.Optical.PhaseSlab.PhaseTransport
import Curvature.Optical.PhaseSlab.PhaseValues
import Curvature.Strategy.Provisional.CapBounds
import Curvature.Strategy.Provisional.PlaneLengths
import Curvature.Strategy.Provisional.Transition

/-!
# The Jacobian of the cap transition

For Lemma `st:fd152-2:cap-metric`. The components of the planar transition at time zero are the
angular derivatives `d_ωv_σ[w_j]` along the section. Since `d_xv_σ = b⁻¹g(N,·)`, its derivative is
`b⁻¹γ(Y_j,·)`, where `Y_j` represents the screen vector `d_ωN[w_j]` in the graph labels. The full
graph chart bounds `b⁻¹` by the comparison constant.
-/

open Filter MeasureTheory Set Matrix Manifold
open scoped Curvature.Optical.Slab ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Heat.Plane (Comparable)
open Optical
open Optical.AngularGeometry.PositivePhase (slice_smooth)
open Optical.InducedConnection (project_pair)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (AngularBasis join join_succ labelIso labelIso_succ)
open Optical.PhaseSlab (angularValue grad_angular)
open Parabolic (spatialDeriv)

set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ : ℝ} {T : TransportedDatum S}

/-! ### The angular labels and their differentials -/

/-- The planar angular labels are the components of `d_ωv_σ`. -/
theorem angularLabels_snd (σ : Sign) {θ : Sphere} (a : AngularBasis θ) (p : Event) (i : Fin 2) :
    (angularLabels T σ a p).2 i = angularD (fun ν => T.v σ p ν) θ (a i) := by
  have h : join (angularLabels T σ a p) =
      labelIso a (NormalData.Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) p.1 θ p.2) :=
    join.apply_symm_apply _
  rw [← join_succ,h,labelIso_succ]
  rfl

theorem normal_eq (σ : Sign) (θ : Sphere) (x : Space) :
    PhaseSlab.normal (T.phase σ) (0,x) θ = T.V σ (0,x) θ :=
  congrArg Prod.snd (T.phase_N (p := (0,x)) (zero_time T))

theorem angularValue_eq (σ : Sign) (θ : Sphere) (e : planeAt θ) :
    (fun x : Space => angularD (fun ν => T.v σ (0,x) ν) θ e) =
      fun x => -angularValue (T.phase σ) θ e (0,x) := funext fun x => by
  change _ = -angularD (fun ν => -T.v σ (0,x) ν) θ e
  rw [PhaseSlab.angularD_neg,_root_.neg_apply,neg_neg]

theorem angularValue_smooth (σ : Sign) (θ : Sphere) (e : planeAt θ) :
    ContDiff ℝ ∞ fun x : Space => angularD (fun ν => T.v σ (0,x) ν) θ e := by
  rw [angularValue_eq]
  exact (slice_smooth (PhaseSlab.smooth_angular (T.phase σ) θ e) (zero_time T)).contDiff.neg

/-- `d_x(d_ωv_σ[e]) = b⁻¹g(d_ωN[e],·)` on the tangent vectors of the section. -/
theorem angularValue_deriv (σ : Sign) (θ : Sphere) (e : planeAt θ) (x v : Space)
    (hv : T.momentum σ (0,x) θ v = 0) :
    fderiv ℝ (fun x => angularD (fun ν => T.v σ (0,x) ν) θ e) x v =
      (T.b σ (0,x) θ)⁻¹ * T.slab.slice (0,x) (angularD (fun ν => T.V σ (0,x) ν) θ e) v := by
  have hp : ((0:ℝ),x).1 ∈ Icc 0 S := zero_time T
  have h₁ := T.slab.grad_pair hp (angularValue (T.phase σ) θ e) v
  have hN : PhaseSlab.normalD (T.phase σ) (0,x) θ = angularD (fun ν => T.V σ (0,x) ν) θ :=
    congrArg (fun f => angularD f θ) (funext fun ν => normal_eq σ ν x)
  have h₀ : T.slab.slice (0,x) (T.V σ (0,x) θ) v = 0 := by
    rw [TransportedDatum.V,map_smul,_root_.smul_apply,T.slice_pair_raised hp,hv,smul_zero]
  rw [grad_angular (T.phase σ) hp e,hN,normal_eq,T.phase_b hp] at h₁
  change T.slab.slice (0,x) (-((T.b σ (0,x) θ)⁻¹ • angularD (fun ν => T.V σ (0,x) ν) θ e) +
    (_ : ℝ) • T.V σ (0,x) θ) v = (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ)
      (fun x => angularValue (T.phase σ) θ e (0,x)) x : Space →L[ℝ] ℝ) v at h₁
  rw [mfderiv_eq_fderiv,map_add,map_neg,map_smul,map_smul,_root_.add_apply,_root_.neg_apply,
    _root_.smul_apply,_root_.smul_apply,h₀,smul_zero,add_zero,smul_eq_mul] at h₁
  rw [angularValue_eq,fderiv_fun_neg]
  exact (congrArg Neg.neg h₁).symm.trans (neg_neg _)

/-! ### The charts at time zero -/

namespace FaceChart
variable {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ)

/-- The differential of a chart is the inverse of the differential of its inverse. -/
theorem deriv_inverse {t : ℝ} (ht : t ∈ Icc 0 S) (x v : Space) :
    spatialDeriv C.X (t,C.inverse (t,x)) (fderiv ℝ (fun x => C.inverse (t,x)) x v) = v := by
  have hX := ((C.smooth.spatial ht).differentiable (by simp) (C.inverse (t,x))).hasFDerivAt
  have hI := ((C.slices.smooth.spatial ht).differentiable (by simp) x).hasFDerivAt
  have hc := hX.comp x hI
  have he : (fun q => C.X (t,q)) ∘ (fun x => C.inverse (t,x)) = id :=
    funext (C.slices.left t ht)
  rw [he] at hc
  exact DFunLike.congr_fun (hc.unique (hasFDerivAt_id x)) v

/-- In a full chart of comparison D the slope `b⁻¹ = |d_xv_σ|` is at most D. -/
theorem slope_le {D : ℝ} (hD : 1 ≤ D) (h : C.Comparison D) (q : FaceLabels) :
    (T.b σ (0,C.X (0,q)) θ)⁻¹ ≤ D := by
  have ht := zero_time T
  have hp : ((0:ℝ),C.X (0,q)).1 ∈ Icc 0 S := ht
  have hb := T.b_pos hp (σ := σ) (θ := θ)
  let w := fderiv ℝ (fun x => C.inverse (0,x)) (C.X (0,q)) (T.V σ (0,C.X (0,q)) θ)
  have hw : spatialDeriv C.X (0,q) w = T.V σ (0,C.X (0,q)) θ := by
    have hi := C.deriv_inverse ht (C.X (0,q)) (T.V σ (0,C.X (0,q)) θ)
    rwa [C.slices.right 0 ht q] at hi
  have h₁ : w.1 = (T.b σ (0,C.X (0,q)) θ)⁻¹ := by
    have hu := T.V_unit hp (σ := σ) (θ := θ)
    rw [← C.momentum_deriv ht q w,hw,← T.slice_pair_raised hp]
    refine eq_inv_of_mul_eq_one_right ?_
    refine Eq.trans ?_ hu
    conv_rhs => rw [show T.slab.slice (0,C.X (0,q)) (T.V σ (0,C.X (0,q)) θ) =
      T.b σ (0,C.X (0,q)) θ • T.slab.slice (0,C.X (0,q)) (T.raised σ (0,C.X (0,q)) θ) from
        map_smul _ _ _]
    rfl
  have h₂ : C.metric (0,q) w w = 1 := by
    rw [C.metric_apply,hw]
    exact T.V_unit hp
  have h₃ := (h 0 ht q w).1
  rw [h₂,inv_mul_le_iff₀ (zero_lt_one.trans_le hD),mul_one,h₁] at h₃
  refine le_of_sq_le_sq ?_ (zero_le_one.trans hD)
  have h₄ : D ≤ D^2 := by nlinarith
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h₃.trans h₄)

end FaceChart

/-! ### The transition in the graph labels -/

namespace LabelCharts
variable {h : UniformDatum T Λ} (L : LabelCharts h) (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The point of the cap with the graph label y. -/
abbrev capPoint (y : R₂) : Space := (L.graphChart σ θ).X (0,(c,y))

theorem capPoint_smooth : ContDiff ℝ ∞ (L.capPoint σ θ c) :=
  ((L.graphChart σ θ).smooth.spatial (zero_time T)).comp (contDiff_const.prodMk contDiff_id)

theorem capPoint_fderiv (y e : R₂) : fderiv ℝ (L.capPoint σ θ c) y e =
    spatialDeriv (L.graphChart σ θ).X (0,(c,y)) (0,e) := by
  rw [← L.capSection_tangent σ θ c y e]
  exact congrArg (fun f => fderiv ℝ f y e) (funext fun y => (L.capSection_X σ θ c y).symm)

theorem capPoint_tangent (y e : R₂) :
    T.momentum σ (0,L.capPoint σ θ c y) θ (fderiv ℝ (L.capPoint σ θ c) y e) = 0 := by
  rw [L.capPoint_fderiv]
  exact (L.graphChart σ θ).momentum_deriv (zero_time T) (c,y) (0,e)

/-- The components of the transition are the angular derivatives of the phase on the cap. -/
theorem planar_component (y : R₂) (j : Fin 2) : L.planar σ θ c y j =
    angularD (fun ν => T.v σ (0,L.capPoint σ θ c y) ν) θ (L.round σ θ j) := by
  have h₁ : L.planar σ θ c y = (angularLabels T σ (L.round σ θ) (0,L.graph σ θ 0 (c,y))).2 :=
    congrArg Prod.snd (L.angular_symm σ θ 0 (zero_time T) _)
  rw [h₁,angularLabels_snd]
  rfl

variable {K : ℝ} (P : Comparable K)

/-- The vector field on the plane that represents `d_ωN[w_j]` in the graph labels. -/
def turnField (j : Fin 2) (y : R₂) : R₂ :=
  (L.capSection σ θ c).planar P (capArrays T σ).g
    (fun x => InitialCap.delta (capArrays T σ).N θ x (L.round σ θ j)) y

theorem turnField_pair (j : Fin 2) (y e : R₂) : P.g y (L.turnField σ θ c P j y) e =
    T.slab.slice (0,L.capPoint σ θ c y)
      (angularD (fun ν => T.V σ (0,L.capPoint σ θ c y) ν) θ (L.round σ θ j))
        (fderiv ℝ (L.capPoint σ θ c) y e) := by
  refine (project_pair (P.chart.invertible y (mem_univ y)) _ _ _ _).trans ?_
  rw [capArrays_metric,L.capSection_X,L.capSection_tangent,← L.capPoint_fderiv]
  refine congrArg (fun w => T.slab.slice (0,L.capPoint σ θ c y) w _) ?_
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ (fun ν => T.V σ (0,L.capPoint σ θ c y) ν) θ := by
    have hn := PhaseSlab.normal_smooth (T.phase σ) (p := (0,L.capPoint σ θ c y))
      (zero_time T) (mem_univ θ)
    rwa [show (fun ν => PhaseSlab.normal (T.phase σ) (0,L.capPoint σ θ c y) ν) =
      fun ν => T.V σ (0,L.capPoint σ θ c y) ν from funext fun ν => normal_eq σ ν _] at hn
  exact (PhaseSlab.angularD_radial hs _).symm

/-- `∂_eZ_j = b⁻¹γ(Y_j,e)`. -/
theorem planar_fderiv (j : Fin 2) (y e : R₂) : fderiv ℝ (fun y => L.planar σ θ c y j) y e =
    (T.b σ (0,L.capPoint σ θ c y) θ)⁻¹ * P.g y (L.turnField σ θ c P j y) e := by
  have hF := (angularValue_smooth (T := T) σ θ (L.round σ θ j)).differentiable (by simp)
    (L.capPoint σ θ c y)
  have hX := (L.capPoint_smooth σ θ c).differentiable (by simp) y
  have hc := hF.hasFDerivAt.comp y hX.hasFDerivAt
  have he : (fun y => L.planar σ θ c y j) =
      (fun x => angularD (fun ν => T.v σ (0,x) ν) θ (L.round σ θ j)) ∘ L.capPoint σ θ c :=
    funext fun y => L.planar_component σ θ c y j
  rw [he,hc.fderiv]
  change fderiv ℝ _ (L.capPoint σ θ c y) (fderiv ℝ (L.capPoint σ θ c) y e) = _
  rw [angularValue_deriv σ θ _ _ _ (L.capPoint_tangent σ θ c y e),L.turnField_pair]

/-! ### The slope -/

theorem logb_eq (x : Space) : (T.phase σ).logb θ (0,x) = Real.log (T.b σ (0,x) θ) :=
  congrArg Real.log (T.phase_b (p := (0,x)) (zero_time T))

theorem slope_smooth : ContDiff ℝ ∞ fun y => (T.b σ (0,L.capPoint σ θ c y) θ)⁻¹ := by
  have hl : ContDiff ℝ ∞ fun x : Space => (T.phase σ).logb θ (0,x) :=
    (slice_smooth ((T.phase σ).smooth_logb (mem_univ θ)) (zero_time T)).contDiff
  have he : (fun y => (T.b σ (0,L.capPoint σ θ c y) θ)⁻¹) =
      fun y => Real.exp (-(T.phase σ).logb θ (0,L.capPoint σ θ c y)) := funext fun y => by
    rw [logb_eq,Real.exp_neg,Real.exp_log (T.b_pos (p := (0,_)) (zero_time T))]
  rw [he]
  exact (hl.comp (L.capPoint_smooth σ θ c)).neg.exp

/-- The logarithmic derivative of the slope is `-d_P log b`. -/
theorem slope_fderiv (y r : R₂) :
    fderiv ℝ (fun y => (T.b σ (0,L.capPoint σ θ c y) θ)⁻¹) y r =
      -((T.b σ (0,L.capPoint σ θ c y) θ)⁻¹ * (capArrays T σ).dlogb θ (L.capPoint σ θ c y)
        (fderiv ℝ (L.capPoint σ θ c) y r)) := by
  set x := L.capPoint σ θ c y with hx
  set v := fderiv ℝ (L.capPoint σ θ c) y r with hv
  have hp : ((0:ℝ),x).1 ∈ Icc 0 S := zero_time T
  have hs := (T.phase σ).smooth_logb (mem_univ θ)
  have hl : ContDiff ℝ ∞ fun x : Space => (T.phase σ).logb θ (0,x) :=
    (slice_smooth hs (zero_time T)).contDiff
  have hd : (capArrays T σ).dlogb θ x v =
      fderiv ℝ (fun x : Space => (T.phase σ).logb θ (0,x)) x v := by
    change AngularGeometry.NormalSlab.diff _ ((T.phase σ).logb θ) (0,x)
      ((T.phase σ).proj (0,x) θ ((0:ℝ),v)) = _
    have h₀ : T.proj σ (0,x) θ v = v := by
      change v - T.slab.slice (0,x) (T.V σ (0,x) θ) v • T.V σ (0,x) θ = v
      have ht : T.slab.slice (0,x) (T.V σ (0,x) θ) v = 0 := by
        rw [TransportedDatum.V,map_smul,_root_.smul_apply,T.slice_pair_raised hp,
          L.capPoint_tangent σ θ c y r,smul_zero]
      rw [ht,zero_smul,sub_zero]
    rw [T.phase_proj hp,h₀,PhaseSlab.diff_slice hs hp T.slab]
    change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) (fun x => (T.phase σ).logb θ (0,x)) x : Space →L[ℝ] ℝ) v = _
    rw [mfderiv_eq_fderiv]
    rfl
  have he : (fun y => (T.b σ (0,L.capPoint σ θ c y) θ)⁻¹) =
      fun y => Real.exp (-(T.phase σ).logb θ (0,L.capPoint σ θ c y)) := funext fun y => by
    rw [logb_eq,Real.exp_neg,Real.exp_log (T.b_pos (p := (0,_)) (zero_time T))]
  have h₁ := (hl.differentiable (by simp) x).hasFDerivAt.comp y
    ((L.capPoint_smooth σ θ c).differentiable (by simp) y).hasFDerivAt
  have h₂ := h₁.neg.exp
  have h₃ := DFunLike.congr_fun h₂.fderiv r
  have hb : (T.b σ (0,x) θ)⁻¹ = Real.exp (-(T.phase σ).logb θ (0,x)) := by
    rw [logb_eq,Real.exp_neg,Real.exp_log (T.b_pos hp)]
  rw [he,hd,hb]
  refine h₃.trans ?_
  change Real.exp (-(T.phase σ).logb θ (0,x)) *
    -(fderiv ℝ (fun x : Space => (T.phase σ).logb θ (0,x)) x v) = _
  ring

theorem turnField_smooth (j : Fin 2) : ContDiff ℝ ∞ (L.turnField σ θ c P j) := by
  have hb : ContDiff ℝ ∞ fun y => ((T.b σ (0,L.capPoint σ θ c y) θ)⁻¹)⁻¹ :=
    (L.slope_smooth σ θ c).inv fun y =>
      (inv_pos.mpr (T.b_pos (p := (0,_)) (zero_time T))).ne'
  have hZ : ContDiff ℝ ∞ (fderiv ℝ fun y => L.planar σ θ c y j) :=
    ((EuclideanSpace.proj j : R₂ →L[ℝ] ℝ).contDiff.comp (L.planar σ θ c).contDiff).fderiv_right
      (m := ∞) (by simp)
  have hi := contDiffOn_univ.mp P.chart.smooth_inverse
  have he : L.turnField σ θ c P j = fun y => (P.g y).inverse
      (((T.b σ (0,L.capPoint σ θ c y) θ)⁻¹)⁻¹ • fderiv ℝ (fun y => L.planar σ θ c y j) y) := by
    funext y
    refine (P.chart.invertible y (mem_univ y)).injective ?_
    rw [(P.chart.invertible y (mem_univ y)).self_apply_inverse]
    refine ContinuousLinearMap.ext fun e => ?_
    rw [_root_.smul_apply,L.planar_fderiv σ θ c P,smul_eq_mul,← mul_assoc,inv_mul_cancel₀
      (inv_pos.mpr (T.b_pos (p := (0,_)) (zero_time T))).ne',one_mul]
  rw [he]
  exact hi.clm_apply (hb.smul hZ)

end LabelCharts
end Curvature.Strategy.Provisional
