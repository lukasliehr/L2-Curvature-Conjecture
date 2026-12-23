import Curvature.Strategy.Provisional.CapJacobian

/-!
# Derivative of the cap transition

Lemma `st:fd152-2:cap-metric`. The second derivative of the transition `Z` from graph to angular
labels at time zero is a combination of `d_P log b`, of the intrinsic derivatives of `d_ωN[w_j]` and
of the derivative of the graph metric. All of these have size `a` in `L²` by the cap bounds. The
angular metric is the image of the graph metric under `Z`, so its derivative follows by the product
rule and a change of variables.
-/

open Filter MeasureTheory Set Matrix Manifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive.Rays (TransportedDatum)
open Heat.Plane (Comparable)
open Optical
open Optical.InitialCap (connectionForm)
open Optical.NormalData (Sign)
open Parabolic (spatialDeriv)
open Sobolev (classicalGradient)

set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ : ℝ} {T : TransportedDatum S}

namespace FaceChart
variable {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ) {D : ℝ}

theorem section_smooth (c : ℝ) : ContDiff ℝ ∞ fun y : R₂ => C.X (0,(c,y)) :=
  (C.smooth.spatial (zero_time T)).comp (contDiff_const.prodMk contDiff_id)

theorem section_fderiv (c : ℝ) (y e : R₂) : fderiv ℝ (fun y : R₂ => C.X (0,(c,y))) y e =
    spatialDeriv C.X (0,(c,y)) (0,e) := by
  have h₁ := ((C.smooth.spatial (zero_time T)).differentiable (by simp) (c,y)).hasFDerivAt
  exact DFunLike.congr_fun (h₁.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) c y)).fderiv e

theorem capPlane_pair (hD : 1 ≤ D) (h : C.Comparison D) (c : ℝ) (y v w : R₂) :
    (C.capPlane hD h c).g y v w = T.slab.slice (0,C.X (0,(c,y)))
      (fderiv ℝ (fun y : R₂ => C.X (0,(c,y))) y v)
      (fderiv ℝ (fun y : R₂ => C.X (0,(c,y))) y w) := by
  rw [C.section_fderiv,C.section_fderiv]
  rfl

end FaceChart

namespace PrefixLabels
variable {h : UniformDatum T Λ} {o : T.slab.Oriented} {L : PrefixLabels h o} {D : ℝ}

namespace Comparison
variable (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The plane with the metric `γ_g(0)` of a cap in its graph labels. -/
def graphPlane : Comparable D := (L.graphChart σ θ).capPlane H.one (H.graph σ θ) c

/-- The plane with the metric `γ_a(0)` of a cap in its angular labels. -/
def angularPlane : Comparable D := (L.angularChart σ θ).capPlane H.one (H.angular σ θ) c

theorem graphPlane_matrix (y : R₂) : (H.graphPlane σ θ c).matrix y =
    (L.graphChart σ θ).sectionMatrix (0,(c,y)) :=
  (L.graphChart σ θ).capPlane_matrix H.one (H.graph σ θ) c y

theorem angularPlane_matrix (z : R₂) : (H.angularPlane σ θ c).matrix z =
    (L.angularChart σ θ).sectionMatrix (0,(c,z)) :=
  (L.angularChart σ θ).capPlane_matrix H.one (H.angular σ θ) c z

/-- The length of `d_P log b` on the cap. -/
def lapseLength (y : R₂) : ℝ := Tensor.metricNorm ((H.graphPlane σ θ c).riemannian.flat y)
  ((L.capSection σ θ c).covector ((capArrays T σ).dlogb θ) y)

/-- The length of `∇^P(d_ωN[w_j])` on the cap. -/
def turnLength (j : Fin 2) (y : R₂) : ℝ :=
  Tensor.metricNorm ((H.graphPlane σ θ c).riemannian.flat y)
    ((L.capSection σ θ c).covariant (H.graphPlane σ θ c) (capArrays T σ).g
      (fun x => InitialCap.delta (capArrays T σ).N θ x (L.round σ θ j)) y)

theorem lapseLength_continuous : Continuous (H.lapseLength σ θ c) := by
  have he : (fun y : R₂ => (capArrays T σ).dlogb θ (L.capPoint σ θ c y) ∘L
      fderiv ℝ (L.capPoint σ θ c) y) = fun y => -((T.b σ (0,L.capPoint σ θ c y) θ)⁻¹)⁻¹ •
        fderiv ℝ (fun y => (T.b σ (0,L.capPoint σ θ c y) θ)⁻¹) y := funext fun y => by
    refine ContinuousLinearMap.ext fun r => ?_
    have hb := (inv_pos.mpr (T.b_pos (σ := σ) (θ := θ) (p := (0,L.capPoint σ θ c y))
      (zero_time T))).ne'
    rw [_root_.smul_apply,L.slope_fderiv,smul_eq_mul,neg_mul_neg,← mul_assoc,
      inv_mul_cancel₀ hb,one_mul]
    rfl
  have hs := L.slope_smooth σ θ c
  have hc : Continuous fun y : R₂ => (capArrays T σ).dlogb θ (L.capPoint σ θ c y) ∘L
      fderiv ℝ (L.capPoint σ θ c) y := by
    rw [he]
    exact ((hs.continuous.inv₀ fun y => (inv_pos.mpr (T.b_pos (p := (0,_))
      (zero_time T))).ne').neg).smul (hs.continuous_fderiv (by simp))
  refine covector_continuous (H.graphPlane σ θ c)
    (f := fun z => ((capArrays T σ).dlogb θ ((L.capSection σ θ c).X z.2)).comp
      (fderiv ℝ (L.capSection σ θ c).X z.2)) ?_
  rw [show (L.capSection σ θ c).X = L.capPoint σ θ c from funext (L.capSection_X σ θ c)]
  exact hc

theorem turnLength_continuous (j : Fin 2) : Continuous (H.turnLength σ θ c j) :=
  bilinear_continuous (H.graphPlane σ θ c)
    (f := fun z => connectionForm (H.graphPlane σ θ c)
      (L.turnField σ θ c (H.graphPlane σ θ c) j) z.2)
    (connectionForm_continuous _ (L.turnField_smooth σ θ c _ j))

/-! ### The second derivative of the transition -/

/-- The pointwise bound of the second derivatives of a component of the transition. -/
theorem component_second (j : Fin 2) (y r e : R₂) :
    |fderiv ℝ (fderiv ℝ fun y => L.planar σ θ c y j) y r e| ≤
      (D * (2 * √D * H.lapseLength σ θ c y) + 4 * D^2 * H.turnLength σ θ c j y +
        2 * D^2 * ‖fderiv ℝ (H.graphPlane σ θ c).g y‖) * ‖r‖ * ‖e‖ := by
  have hZ : ContDiff ℝ ∞ fun y => L.planar σ θ c y j :=
    (EuclideanSpace.proj j : R₂ →L[ℝ] ℝ).contDiff.comp (L.planar σ θ c).contDiff
  have hd (y e : R₂) : fderiv ℝ (fun y => L.planar σ θ c y j) y e =
      fderiv ℝ (L.planar σ θ c) y e j := by
    have hc := (EuclideanSpace.proj j : R₂ →L[ℝ] ℝ).hasFDerivAt.comp y
      ((L.planar σ θ c).contDiff.differentiable (by simp) y).hasFDerivAt
    exact DFunLike.congr_fun hc.fderiv e
  have hb := T.b_pos (σ := σ) (θ := θ) (p := (0,L.capPoint σ θ c y)) (zero_time T)
  refine second_bound (H.graphPlane σ θ c) (β := fun y => (T.b σ (0,L.capPoint σ θ c y) θ)⁻¹)
    (Y := L.turnField σ θ c (H.graphPlane σ θ c) j)
    ((L.slope_smooth σ θ c).differentiable (by simp))
    ((L.turnField_smooth σ θ c _ j).differentiable (by simp))
    (hZ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (L.planar_fderiv σ θ c (H.graphPlane σ θ c) j) y (inv_pos.mpr hb)
    ((L.graphChart σ θ).slope_le H.one (H.graph σ θ) (c,y)) (fun e => ?_) (fun r => ?_) r e
  · rw [hd]
    exact (PiLp.norm_apply_le (fderiv ℝ (L.planar σ θ c) y e) j).trans (H.planar_bound σ θ c y e)
  · rw [L.slope_fderiv,abs_neg,abs_mul,abs_of_pos (inv_pos.mpr hb)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hb).le
    have hc := covector_component (H.graphPlane σ θ c)
      (fun z => ((capArrays T σ).dlogb θ ((L.capSection σ θ c).X z.2)).comp
        (fderiv ℝ (L.capSection σ θ c).X z.2)) y r
    have he : (L.capSection σ θ c).X = L.capPoint σ θ c := funext (L.capSection_X σ θ c)
    have hl : (((capArrays T σ).dlogb θ ((L.capSection σ θ c).X y)).comp
        (fderiv ℝ (L.capSection σ θ c).X y)) r = (capArrays T σ).dlogb θ (L.capPoint σ θ c y)
          (fderiv ℝ (L.capPoint σ θ c) y r) := by
      rw [he]
      rfl
    exact (congrArg abs hl).symm.trans_le (hc.trans_eq (mul_right_comm _ _ _))

/-- The pointwise bound of the second derivative of the transition. -/
theorem planar_second (y : R₂) : ‖fderiv ℝ (fderiv ℝ (L.planar σ θ c)) y‖ ≤
    ∑ i, ![4 * D * √D,4 * D^2,4 * D^2,4 * D^2] i *
      ![H.lapseLength σ θ c,H.turnLength σ θ c 0,H.turnLength σ θ c 1,
        fun y => ‖fderiv ℝ (H.graphPlane σ θ c).g y‖] i y := by
  have hZ := (L.planar σ θ c).contDiff
  have hd : DifferentiableAt ℝ (fderiv ℝ (L.planar σ θ c)) y :=
    (hZ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have hj (j : Fin 2) (r e : R₂) : fderiv ℝ (fderiv ℝ (L.planar σ θ c)) y r e j =
      fderiv ℝ (fderiv ℝ fun y => L.planar σ θ c y j) y r e := by
    let A : (R₂ →L[ℝ] R₂) →L[ℝ] R₂ →L[ℝ] ℝ :=
      ContinuousLinearMap.compL ℝ R₂ R₂ ℝ (EuclideanSpace.proj j)
    have he : (fderiv ℝ fun y => L.planar σ θ c y j) =
        fun y => A (fderiv ℝ (L.planar σ θ c) y) := funext fun y =>
      ((EuclideanSpace.proj j : R₂ →L[ℝ] ℝ).hasFDerivAt.comp y
        (hZ.differentiable (by simp) y).hasFDerivAt).fderiv
    have h₁ : HasFDerivAt (fun y => A (fderiv ℝ (L.planar σ θ c) y))
        (A.comp (fderiv ℝ (fderiv ℝ (L.planar σ θ c)) y)) y := A.hasFDerivAt.comp y hd.hasFDerivAt
    rw [he,h₁.fderiv]
    rfl
  have hv (v : R₂) : ‖v‖ ≤ |v 0| + |v 1| := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    nlinarith [abs_nonneg (v 0),abs_nonneg (v 1)]
  have hs : ∑ i, ![4 * D * √D,4 * D^2,4 * D^2,4 * D^2] i *
      ![H.lapseLength σ θ c,H.turnLength σ θ c 0,H.turnLength σ θ c 1,
        fun y => ‖fderiv ℝ (H.graphPlane σ θ c).g y‖] i y =
      (D * (2 * √D * H.lapseLength σ θ c y) + 4 * D^2 * H.turnLength σ θ c 0 y +
        2 * D^2 * ‖fderiv ℝ (H.graphPlane σ θ c).g y‖) +
      (D * (2 * √D * H.lapseLength σ θ c y) + 4 * D^2 * H.turnLength σ θ c 1 y +
        2 * D^2 * ‖fderiv ℝ (H.graphPlane σ θ c).g y‖) := by
    simp [Fin.sum_univ_four]
    ring
  have hD := zero_lt_one.trans_le H.one
  have hl : 0 ≤ H.lapseLength σ θ c y := Real.sqrt_nonneg _
  have ht (j) : 0 ≤ H.turnLength σ θ c j y := Real.sqrt_nonneg _
  have ht₀ := ht 0
  have ht₁ := ht 1
  rw [hs]
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun r e => ?_
  refine (hv _).trans ?_
  rw [hj,hj,add_mul,add_mul]
  exact add_le_add (H.component_second σ θ c 0 y r e) (H.component_second σ θ c 1 y r e)

/-! ### The angular metric -/

/-- The angular metric is the image of the graph metric under the transition. -/
theorem angular_pair (y v w : R₂) : (H.angularPlane σ θ c).g (L.planar σ θ c y)
    (fderiv ℝ (L.planar σ θ c) y v) (fderiv ℝ (L.planar σ θ c) y w) =
      (H.graphPlane σ θ c).g y v w := by
  have hX := (L.angularChart σ θ).section_smooth c
  have hZ := (L.planar σ θ c).contDiff
  have he : (fun z : R₂ => (L.angularChart σ θ).X (0,(c,z))) ∘ L.planar σ θ c =
      fun y => (L.graphChart σ θ).X (0,(c,y)) := funext fun y =>
    congrArg Prod.snd (L.face_planar σ θ c (p := (0,y)) (zero_time T))
  have hd := (hX.differentiable (by simp) (L.planar σ θ c y)).hasFDerivAt.comp y
    (hZ.differentiable (by simp) y).hasFDerivAt
  rw [he] at hd
  have h₁ (v : R₂) : fderiv ℝ (fun z : R₂ => (L.angularChart σ θ).X (0,(c,z))) (L.planar σ θ c y)
      (fderiv ℝ (L.planar σ θ c) y v) =
        fderiv ℝ (fun y : R₂ => (L.graphChart σ θ).X (0,(c,y))) y v :=
    (DFunLike.congr_fun hd.fderiv v).symm
  rw [angularPlane,graphPlane,FaceChart.capPlane_pair,FaceChart.capPlane_pair,h₁,h₁]
  exact congrArg (fun x => T.slab.slice (0,x) _ _) (congrFun he y)

/-- The derivative of the angular metric at the image of a label. -/
theorem angular_deriv (y : R₂) : ‖fderiv ℝ (H.angularPlane σ θ c).g (L.planar σ θ c y)‖ ≤
    D^3 * ‖fderiv ℝ (H.graphPlane σ θ c).g y‖ +
      2 * D^3 * ‖fderiv ℝ (fderiv ℝ (L.planar σ θ c)) y‖ := by
  set Z := L.planar σ θ c with hZd
  set P := H.graphPlane σ θ c with hP
  set Q := H.angularPlane σ θ c with hQ
  have hD := zero_lt_one.trans_le H.one
  have hZ := Z.contDiff
  have hd : HasFDerivAt (fderiv ℝ Z) (fderiv ℝ (fderiv ℝ Z) y) y :=
    ((hZ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have hc : HasFDerivAt (fun y => Q.g (Z y)) ((fderiv ℝ Q.g (Z y)).comp (fderiv ℝ Z y)) y :=
    (Q.smooth.differentiable (by simp) (Z y)).hasFDerivAt.comp y
      (hZ.differentiable (by simp) y).hasFDerivAt
  have hr (r v w : R₂) : fderiv ℝ Q.g (Z y) (fderiv ℝ Z y r) (fderiv ℝ Z y v) (fderiv ℝ Z y w) =
      fderiv ℝ P.g y r v w - Q.g (Z y) (fderiv ℝ (fderiv ℝ Z) y r v) (fderiv ℝ Z y w) -
        Q.g (Z y) (fderiv ℝ Z y v) (fderiv ℝ (fderiv ℝ Z) y r w) := by
    have h₁ := (hc.clm_apply (hd.clm_apply (hasFDerivAt_const v y))).clm_apply
      (hd.clm_apply (hasFDerivAt_const w y))
    have h₂ := ((P.smooth.differentiable (by simp) y).hasFDerivAt.clm_apply
      (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)
    have he : (fun y => Q.g (Z y) (fderiv ℝ Z y v) (fderiv ℝ Z y w)) = fun y => P.g y v w :=
      funext fun y => H.angular_pair σ θ c y v w
    rw [he] at h₁
    have h₃ := DFunLike.congr_fun (h₁.unique h₂) r
    simp at h₃
    linear_combination h₃
  let Y := fderiv ℝ Z.symm (Z y)
  have hY (u : R₂) : ‖Y u‖ ≤ D * ‖u‖ := H.planar_symm_bound σ θ c _ u
  have hi (u : R₂) : fderiv ℝ Z y (Y u) = u := by
    have hs := (Z.symm.contDiff.differentiable (by simp) (Z y)).hasFDerivAt
    have hz : HasFDerivAt Z (fderiv ℝ Z y) (Z.symm (Z y)) := by
      rw [Z.symm_apply_apply]
      exact (hZ.differentiable (by simp) y).hasFDerivAt
    have hf := hz.comp (Z y) hs
    have hid : ⇑Z ∘ ⇑Z.symm = id := funext Z.apply_symm_apply
    rw [hid] at hf
    exact DFunLike.congr_fun (hf.unique (hasFDerivAt_id (Z y))) u
  set G := ‖fderiv ℝ P.g y‖ with hG
  set J := ‖fderiv ℝ (fderiv ℝ Z) y‖ with hJ
  have hG₀ : 0 ≤ G := norm_nonneg _
  have hJ₀ : 0 ≤ J := norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  have hw := norm_nonneg w
  have t₁ : |fderiv ℝ P.g y (Y u) (Y v) (Y w)| ≤ D^3 * G * ‖u‖ * ‖v‖ * ‖w‖ := by
    calc _ ≤ G * ‖Y u‖ * ‖Y v‖ * ‖Y w‖ :=
          ((fderiv ℝ P.g y (Y u)).le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((fderiv ℝ P.g y).le_opNorm _) (norm_nonneg _))
              (norm_nonneg _))
      _ ≤ G * (D * ‖u‖) * (D * ‖v‖) * (D * ‖w‖) := by
          gcongr
          · exact hY u
          · exact hY v
          · exact hY w
      _ = _ := by ring
  have hs (a b : R₂) : ‖fderiv ℝ (fderiv ℝ Z) y (Y a) (Y b)‖ ≤ J * (D * ‖a‖) * (D * ‖b‖) :=
    ((fderiv ℝ (fderiv ℝ Z) y).le_opNorm₂ _ _).trans (by
      gcongr
      · exact hY a
      · exact hY b)
  have t₂ : |Q.g (Z y) (fderiv ℝ (fderiv ℝ Z) y (Y u) (Y v)) w| ≤ D^3 * J * ‖u‖ * ‖v‖ * ‖w‖ := by
    refine (plane_pair_le Q (Z y) _ _).trans ?_
    calc _ ≤ D * (J * (D * ‖u‖) * (D * ‖v‖)) * ‖w‖ := by
          gcongr
          exact hs u v
      _ = _ := by ring
  have t₃ : |Q.g (Z y) v (fderiv ℝ (fderiv ℝ Z) y (Y u) (Y w))| ≤ D^3 * J * ‖u‖ * ‖v‖ * ‖w‖ := by
    refine (plane_pair_le Q (Z y) _ _).trans ?_
    calc _ ≤ D * ‖v‖ * (J * (D * ‖u‖) * (D * ‖w‖)) := by
          gcongr
          exact hs u w
      _ = _ := by ring
  have he := hr (Y u) (Y v) (Y w)
  rw [hi,hi,hi] at he
  rw [he,Real.norm_eq_abs]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  refine (add_le_add (add_le_add t₁ t₂) t₃).trans_eq (by ring)

/-! ### The norms -/

variable {a C A : ℝ} {p : Heat.Profiles}

/-- The constant of the second derivative of the transition. -/
def secondCost (D : ℝ) : ℝ := 4 * D * √D + 12 * D^2

theorem secondCost_le (hD : 1 ≤ D) : 1 ≤ secondCost D := by
  have h₀ : 0 ≤ 4 * D * √D := by positivity
  have h₁ : 1 ≤ D^2 := one_le_pow₀ hD
  rw [secondCost]
  linarith

/-- The norms of the second derivative of the transition and of the derivative of the graph
metric. -/
theorem second_norm (B : CapBounds L.toLabelCharts p a C) (hA : 1 ≤ A)
    (hG : ∀ y, ‖fderiv ℝ (H.graphPlane σ θ c).g y‖ ≤
      A * ‖classicalGradient (H.graphPlane σ θ c).matrix y‖) :
    eLpNorm (fderiv ℝ (fderiv ℝ (L.planar σ θ c))) 2 volume ≤
        ENNReal.ofReal (secondCost D * (A * √D * (C * a))) ∧
      eLpNorm (fun y => ‖fderiv ℝ (H.graphPlane σ θ c).g y‖) 2 volume ≤
        ENNReal.ofReal (A * √D * (C * a)) := by
  set P := H.graphPlane σ θ c with hP
  have hD := zero_lt_one.trans_le H.one
  obtain ⟨r₁,r₂,r₃,-⟩ := B.rows σ θ c P (H.graphPlane_matrix σ θ c)
  have hb₀ : 0 ≤ C * a := mul_nonneg (zero_le_one.trans B.one_le) B.nonneg
  have hs : 1 ≤ √D := Real.one_le_sqrt.mpr H.one
  have hA₀ := zero_le_one.trans hA
  have hM : 0 ≤ A * √D * (C * a) := by positivity
  have hvol (f : R₂ → ℝ) (hf : eLpNorm f 2 P.μ ≤ ENNReal.ofReal (C * a)) :
      eLpNorm f 2 volume ≤ ENNReal.ofReal (A * √D * (C * a)) := by
    refine ((Sharp.Frame.leaf_two P f).2.trans (mul_le_mul_right hf _)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hA
  have h₁ : eLpNorm (H.lapseLength σ θ c) 2 volume ≤ ENNReal.ofReal (A * √D * (C * a)) := by
    refine hvol _ (le_trans ?_ r₂)
    change InitialCap.areaNorm P 2 ((L.capSection σ θ c).covector ((capArrays T σ).dlogb θ)) ≤ _
    exact (le_self_add.trans le_add_self).trans (le_add_self.trans le_self_add)
  have h₂ (j : Fin 2) : eLpNorm (H.turnLength σ θ c j) 2 volume ≤
      ENNReal.ofReal (A * √D * (C * a)) := by
    refine hvol _ (le_trans ?_ (r₃ (L.round σ θ j) ((L.round σ θ).orthonormal.1 j)))
    change InitialCap.areaNorm P 2 ((L.capSection σ θ c).covariant P (capArrays T σ).g
      (fun x => InitialCap.delta (capArrays T σ).N θ x (L.round σ θ j))) ≤ _
    exact le_add_self
  have h₃ : eLpNorm (fun y => ‖fderiv ℝ P.g y‖) 2 volume ≤ ENNReal.ofReal (A * √D * (C * a)) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := classicalGradient P.matrix)
      (c := A) (.of_forall fun y => ?_) 2).trans ?_
    · rw [norm_norm]
      exact hG y
    · have hr : eLpNorm (classicalGradient P.matrix) 2 volume ≤ ENNReal.ofReal (C * a) :=
        ((le_add_self.trans le_self_add).trans le_self_add).trans r₁
      refine (mul_le_mul_right hr _).trans ?_
      rw [← ENNReal.ofReal_mul hA₀]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hb₀)
      exact le_mul_of_one_le_right hA₀ hs
  refine ⟨?_,h₃⟩
  have hc := combination_bound (μ := volume) (F := fderiv ℝ (fderiv ℝ (L.planar σ θ c)))
    (a := ![4 * D * √D,4 * D^2,4 * D^2,4 * D^2])
    (f := ![H.lapseLength σ θ c,H.turnLength σ θ c 0,H.turnLength σ θ c 1,
      fun y => ‖fderiv ℝ (H.graphPlane σ θ c).g y‖]) (B := A * √D * (C * a))
    (fun i => by fin_cases i <;> simp <;> positivity) hM (fun i => ?_) (H.planar_second σ θ c)
    fun i => ?_
  · refine hc.trans_eq ?_
    rw [secondCost,Fin.sum_univ_four]
    congr 2
    simp
    ring
  · fin_cases i
    · exact (H.lapseLength_continuous σ θ c).aestronglyMeasurable
    · exact (H.turnLength_continuous σ θ c 0).aestronglyMeasurable
    · exact (H.turnLength_continuous σ θ c 1).aestronglyMeasurable
    · exact (P.smooth.continuous_fderiv (by simp)).norm.aestronglyMeasurable
  · fin_cases i
    · exact h₁
    · exact h₂ 0
    · exact h₂ 1
    · exact h₃

/-- The derivative of the angular metric in `L²(dz)`. -/
theorem angular_norm (B : CapBounds L.toLabelCharts p a C) (hA : 1 ≤ A)
    (hG : ∀ y, ‖fderiv ℝ (H.graphPlane σ θ c).g y‖ ≤
      A * ‖classicalGradient (H.graphPlane σ θ c).matrix y‖)
    (hQ : ∀ z, ‖classicalGradient (H.angularPlane σ θ c).matrix z‖ ≤
      A * ‖fderiv ℝ (H.angularPlane σ θ c).g z‖) :
    eLpNorm (classicalGradient (H.angularPlane σ θ c).matrix) 2 volume ≤
      ENNReal.ofReal (A * D * (3 * D^3 * (secondCost D * (A * √D * (C * a))))) := by
  obtain ⟨h₁,h₂⟩ := H.second_norm σ θ c B hA hG
  have hD := zero_lt_one.trans_le H.one
  have hA₀ := zero_le_one.trans hA
  have hK := secondCost_le H.one
  have hb₀ : 0 ≤ C * a := mul_nonneg (zero_le_one.trans B.one_le) B.nonneg
  have hM : 0 ≤ A * √D * (C * a) := by positivity
  set N := secondCost D * (A * √D * (C * a)) with hN
  have hN₀ : 0 ≤ N := mul_nonneg (zero_le_one.trans hK) hM
  set Q := H.angularPlane σ θ c with hQd
  let Z := L.planar σ θ c
  have hZ : ContDiff ℝ 1 Z := Z.contDiff.of_le (by simp)
  have hc : Continuous (fderiv ℝ Q.g) := Q.smooth.continuous_fderiv (by simp)
  have h₃ : eLpNorm (fun y => fderiv ℝ Q.g (Z y)) 2 volume ≤ ENNReal.ofReal (3 * D^3 * N) := by
    have hs := combination_bound (μ := volume) (F := fun y => fderiv ℝ Q.g (Z y))
      (a := ![D^3,2 * D^3]) (f := ![fun y => ‖fderiv ℝ (H.graphPlane σ θ c).g y‖,
        fun y => ‖fderiv ℝ (fderiv ℝ (L.planar σ θ c)) y‖]) (B := N)
      (fun i => by fin_cases i <;> simp <;> positivity) hN₀ (fun i => ?_) (fun y => ?_) fun i => ?_
    · refine hs.trans_eq ?_
      rw [Fin.sum_univ_two]
      congr 2
      simp
      ring
    · fin_cases i
      · exact ((H.graphPlane σ θ c).smooth.continuous_fderiv (by simp)).norm.aestronglyMeasurable
      · exact ((Z.contDiff.fderiv_right (m := ∞) (by simp)).continuous_fderiv
          (by simp)).norm.aestronglyMeasurable
    · rw [Fin.sum_univ_two]
      exact H.angular_deriv σ θ c y
    · fin_cases i
      · exact h₂.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hM hK))
      · exact (eLpNorm_norm _).trans_le h₁
  have h₄ : eLpNorm (fderiv ℝ Q.g) 2 volume ≤ ENNReal.ofReal (D * (3 * D^3 * N)) := by
    have hv := FixedFace.Traces.Labels.volume_le (Φ := Z.toEquiv) (D := D^2) hZ
      fun y => (H.planar_det σ θ c y).2
    refine (eLpNorm_le_of_measure_le_smul hv).trans ?_
    have hm : eLpNorm (fderiv ℝ Q.g) 2 (Measure.map (Z.toEquiv) volume) =
        eLpNorm (fun y => fderiv ℝ Q.g (Z y)) 2 volume :=
      eLpNorm_map_measure hc.aestronglyMeasurable hZ.continuous.aemeasurable
    have hp : ENNReal.ofReal (D^2) ^ (1 / (2:ℝ≥0∞)).toReal = ENNReal.ofReal D := by
      rw [ENNReal.ofReal_rpow_of_pos (pow_pos hD 2)]
      congr 1
      rw [show (1 / (2:ℝ≥0∞)).toReal = 1/2 by norm_num,← Real.sqrt_eq_rpow,Real.sqrt_sq hD.le]
    rw [hm,hp,ENNReal.ofReal_mul hD.le]
    exact mul_le_mul_right h₃ _
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fderiv ℝ Q.g) (c := A)
    (.of_forall hQ) 2).trans ((mul_le_mul_right h₄ _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hA₀,mul_assoc A D]

end Comparison
end PrefixLabels

/-- **Lemma** `st:fd152-2:cap-metric`. For labels of comparison D with the cap bounds at `(a,C)`,
the transition derivative `J = D_yz` at time zero satisfies `‖D_yJ‖₂ + ‖D_zγ_a(0)‖₂ ≤ C'a` on every
face, with a constant that depends on D and C alone. The matrix gradient is the square sum of all
first derivatives of the entries. -/
theorem cap_metric {D C : ℝ} (hD : 1 ≤ D) (hC : 1 ≤ C) : ∃ C' : ℝ, 0 < C' ∧
    ∀ {S Λ a : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
      (L : PrefixLabels h o) {p : Heat.Profiles}, L.Comparison D →
      CapBounds L.toLabelCharts p a C → ∀ (σ : Sign) (θ : Sphere) (c : ℝ),
        eLpNorm (fderiv ℝ (fderiv ℝ (L.planar σ θ c))) 2 volume +
          eLpNorm (classicalGradient fun z => (L.angularChart σ θ).sectionMatrix (0,(c,z))) 2
            volume ≤ ENNReal.ofReal (C' * a) := by
  obtain ⟨A,hA,hm⟩ := metric_gradient
  have hD₀ := zero_lt_one.trans_le hD
  have hC₀ := zero_lt_one.trans_le hC
  have hA₀ := zero_lt_one.trans_le hA
  have hK := zero_lt_one.trans_le (PrefixLabels.Comparison.secondCost_le hD)
  have hs := Real.sqrt_pos.mpr hD₀
  refine ⟨PrefixLabels.Comparison.secondCost D * (A * √D * C) +
    A * D * (3 * D^3 * (PrefixLabels.Comparison.secondCost D * (A * √D * C))),by positivity,?_⟩
  intro S Λ a T h o L p H B σ θ c
  have h₁ := (H.second_norm σ θ c B hA fun y => (hm _ y).1).1
  have h₂ := H.angular_norm σ θ c B hA (fun y => (hm _ y).1) fun z => (hm _ z).2
  rw [show (H.angularPlane σ θ c).matrix = fun z => (L.angularChart σ θ).sectionMatrix (0,(c,z))
    from funext (H.angularPlane_matrix σ θ c)] at h₂
  have ha := B.nonneg
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Curvature.Strategy.Provisional
