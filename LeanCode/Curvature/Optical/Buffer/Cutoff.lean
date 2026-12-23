import Curvature.Optical.Buffer.LabelMeasures
import Curvature.Optical.Buffer.Profiles
import Curvature.Optical.Buffer.Rays

/-!
# Support and derivatives of the transported cutoff

Lemma `st:fd093-1:buffer-cutoff`. In the transported labels the cutoff is the fixed radial function
`z ↦ β(|z - Ψ_{0,ω}(0)|²/ρ²)`, so it is constant along the rays of `nL`. Its support and its
derivatives are those of the profile on the ball of radius `2ρ`. The inverse Lipschitz bound and
the section density `J ≤ A²` give the support in space and the area at the initial time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

section Radial

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] {ρ : ℝ}

/-- The function `β(|z|²/ρ²)`. -/
def radialCut (ρ : ℝ) (z : H) : ℝ := profile (‖z‖^2/ρ^2)

theorem radialCut_one (hρ : 0 < ρ) {z : H} (h : ‖z‖ ≤ ρ) : radialCut ρ z = 1 :=
  profile_one ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg z) h 2))

theorem ratio_gt (hρ : 0 < ρ) {z : H} (h : 2*ρ < ‖z‖) : 4 < ‖z‖^2/ρ^2 := by
  rw [lt_div_iff₀ (by positivity)]
  have := pow_lt_pow_left₀ h (by positivity) two_ne_zero
  linarith [show (2*ρ)^2 = 4*ρ^2 by ring]

theorem radialCut_zero (hρ : 0 < ρ) {z : H} (h : 2*ρ < ‖z‖) : radialCut ρ z = 0 :=
  profile_zero (ratio_gt hρ h).le

variable [InnerProductSpace ℝ H]

theorem radialCut_smooth : ContDiff ℝ ∞ (radialCut ρ : H → ℝ) :=
  profile_smooth.comp ((contDiff_norm_sq ℝ).div_const _)

theorem radialCut_fderiv (z : H) : fderiv ℝ (radialCut ρ) z =
    (deriv profile (‖z‖^2/ρ^2) * (2/ρ^2)) • innerSL ℝ z := by
  have h1 : HasFDerivAt (fun z : H => ‖z‖^2/ρ^2) ((2/ρ^2) • innerSL ℝ z) z := by
    refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.mul_const (ρ^2)⁻¹).congr_fderiv ?_
    ext w
    simp only [smul_apply,smul_eq_mul]
    ring
  have h2 := ((profile_smooth.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt z h1
  rw [mul_smul]
  exact h2.fderiv

theorem radialCut_second (z v w : H) : fderiv ℝ (fderiv ℝ (radialCut ρ)) z v w =
    iteratedDeriv 2 profile (‖z‖^2/ρ^2) * (2/ρ^2) * ⟪z,v⟫ * ((2/ρ^2) * ⟪z,w⟫) +
      deriv profile (‖z‖^2/ρ^2) * ((2/ρ^2) * ⟪v,w⟫) := by
  have h1 : HasFDerivAt (fun z : H => ‖z‖^2/ρ^2) ((2/ρ^2) • innerSL ℝ z) z := by
    refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.mul_const (ρ^2)⁻¹).congr_fderiv ?_
    ext w
    simp only [smul_apply,smul_eq_mul]
    ring
  have hd : ContDiff ℝ ∞ (deriv profile) := (contDiff_infty_iff_deriv.mp profile_smooth).2
  have h2 := (((hd.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt z h1).mul_const (2/ρ^2)
  have h3 := h2.smul (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).hasFDerivAt
  have he : fderiv ℝ (radialCut ρ : H → ℝ) = fun z =>
      (deriv profile (‖z‖^2/ρ^2) * (2/ρ^2)) • innerSL ℝ z := funext radialCut_fderiv
  have h4 : iteratedDeriv 2 profile = deriv (deriv profile) := by
    rw [iteratedDeriv_succ,iteratedDeriv_one]
  rw [he,h4]
  refine (DFunLike.congr_fun (DFunLike.congr_fun h3.fderiv v) w).trans ?_
  change (deriv profile (‖z‖^2/ρ^2) * (2/ρ^2)) * ⟪v,w⟫ +
    ((2/ρ^2) * (deriv (deriv profile) (‖z‖^2/ρ^2) * ((2/ρ^2) * ⟪z,v⟫))) * ⟪z,w⟫ = _
  ring

/-- The derivatives of the cutoff are at most `4b₁/ρ` and `(2b₁+16b₂)/ρ²`. -/
theorem radialCut_bounds (hρ : 0 < ρ) (z : H) :
    ‖fderiv ℝ (radialCut ρ) z‖ ≤ 4*bound 1/ρ ∧
      ‖fderiv ℝ (fderiv ℝ (radialCut ρ)) z‖ ≤ (2*bound 1 + 16*bound 2)/ρ^2 := by
  have hb1 := bound_nonneg 1
  have hb2 := bound_nonneg 2
  rcases le_or_gt ‖z‖ (2*ρ) with hz | hz
  · constructor
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      rw [radialCut_fderiv,smul_apply,innerSL_apply_apply,norm_smul,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2/ρ^2)]
      calc _ ≤ bound 1 * (2/ρ^2) * (‖z‖ * ‖w‖) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (deriv_le _) (by positivity))
              (abs_real_inner_le_norm z w) (abs_nonneg _) (by positivity)
        _ ≤ bound 1 * (2/ρ^2) * ((2*ρ) * ‖w‖) := by gcongr
        _ = _ := by field_simp; ring
    · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
      rw [radialCut_second,Real.norm_eq_abs]
      have h1 : |iteratedDeriv 2 profile (‖z‖^2/ρ^2) * (2/ρ^2) * ⟪z,v⟫ * ((2/ρ^2) * ⟪z,w⟫)| ≤
          bound 2 * (2/ρ^2) * ((2*ρ) * ‖v‖) * ((2/ρ^2) * ((2*ρ) * ‖w‖)) := by
        rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2/ρ^2)]
        have hv := (abs_real_inner_le_norm z v).trans
          (mul_le_mul_of_nonneg_right hz (norm_nonneg v))
        have hw := (abs_real_inner_le_norm z w).trans
          (mul_le_mul_of_nonneg_right hz (norm_nonneg w))
        have := second_le (‖z‖^2/ρ^2)
        gcongr
      have h2 : |deriv profile (‖z‖^2/ρ^2) * ((2/ρ^2) * ⟪v,w⟫)| ≤
          bound 1 * ((2/ρ^2) * (‖v‖ * ‖w‖)) := by
        rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2/ρ^2)]
        have := deriv_le (‖z‖^2/ρ^2)
        have := abs_real_inner_le_norm v w
        gcongr
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      field_simp
      ring
  · have hs : ‖z‖^2/ρ^2 ∉ Icc (1:ℝ) 4 := fun h => absurd h.2 (not_le.mpr (ratio_gt hρ hz))
    have h1 : deriv profile (‖z‖^2/ρ^2) = 0 := by
      have h := profile_deriv_zero 0 hs
      rwa [zero_add,iteratedDeriv_one] at h
    have h2 : iteratedDeriv 2 profile (‖z‖^2/ρ^2) = 0 := profile_deriv_zero 1 hs
    constructor
    · rw [radialCut_fderiv,h1,zero_mul,zero_smul,norm_zero]
      positivity
    · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
      rw [radialCut_second,h1,h2]
      simp only [zero_mul,add_zero,norm_zero]
      positivity

/-- The bounds persist in affine coordinates whose linear part does not increase lengths. -/
theorem radialCut_affine (hρ : 0 < ρ) (c : H) (L : V →L[ℝ] H) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (y : V) :
    ‖fderiv ℝ (fun y => radialCut ρ (c + L y)) y‖ ≤ 4*bound 1/ρ ∧
      ‖fderiv ℝ (fderiv ℝ fun y => radialCut ρ (c + L y)) y‖ ≤ (2*bound 1 + 16*bound 2)/ρ^2 := by
  have ha (y : V) : HasFDerivAt (fun y => c + L y) L y := L.hasFDerivAt.const_add c
  have h1 (y : V) : HasFDerivAt (fun y => radialCut ρ (c + L y))
      ((fderiv ℝ (radialCut ρ) (c + L y)).comp L) y :=
    HasFDerivAt.comp (g := (radialCut ρ : H → ℝ)) y
      ((radialCut_smooth.differentiable (by simp)) (c + L y)).hasFDerivAt (ha y)
  have hd : ContDiff ℝ ∞ (fderiv ℝ (radialCut ρ : H → ℝ)) :=
    radialCut_smooth.fderiv_right (by simp)
  have h2 (y : V) : HasFDerivAt (fun y => fderiv ℝ (radialCut ρ) (c + L y))
      ((fderiv ℝ (fderiv ℝ (radialCut ρ)) (c + L y)).comp L) y :=
    HasFDerivAt.comp (g := fderiv ℝ (radialCut ρ : H → ℝ)) y
      ((hd.differentiable (by simp)) (c + L y)).hasFDerivAt (ha y)
  have he : fderiv ℝ (fun y => radialCut ρ (c + L y)) =
      fun y => (fderiv ℝ (radialCut ρ) (c + L y)).comp L := funext fun y => (h1 y).fderiv
  obtain ⟨b1,b2⟩ := radialCut_bounds hρ (c + L y)
  have hb1 := bound_nonneg 1
  have hb2 := bound_nonneg 2
  constructor
  · rw [(h1 y).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    exact ((fderiv ℝ (radialCut ρ) (c + L y)).le_opNorm _).trans
      (mul_le_mul b1 (hL w) (norm_nonneg _) (by positivity))
  · rw [he]
    have h3 := ((ContinuousLinearMap.compL ℝ V H ℝ).flip L).hasFDerivAt.comp y (h2 y)
    rw [show (fun y => (fderiv ℝ (radialCut ρ) (c + L y)).comp L) =
      ((ContinuousLinearMap.compL ℝ V H ℝ).flip L) ∘
        fun y => fderiv ℝ (radialCut ρ) (c + L y) from rfl,h3.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
    change ‖fderiv ℝ (fderiv ℝ (radialCut ρ)) (c + L y) (L v) (L w)‖ ≤ _
    refine ((fderiv ℝ (fderiv ℝ (radialCut ρ)) (c + L y)).le_opNorm₂ _ _).trans ?_
    exact mul_le_mul (mul_le_mul b2 (hL v) (norm_nonneg _) (by positivity)) (hL w)
      (norm_nonneg _) (by positivity)

end Radial

open Angular (Space Sphere ChartPlane planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)
open NormalizedPhase (AngularBasis join label labelIso)
open Slab (side)

/-- A function on a slab over a vector space with a smooth extension at every point is smooth in
all charts. -/
theorem smooth_of_space {J : Time.Domain} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}
    (h : ContDiffOn ℝ ∞ f (side J.carrier E)) : SmoothFunction J E f := fun χ hχ z hz => by
  have h1 : ContDiffOn ℝ ∞ χ.symm χ.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hχ).contDiffOn
  have h2 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × E => (z.1,χ.symm z.2)) (region J χ) z :=
    contDiffWithinAt_fst.prodMk ((h1 z.2 hz.2.2).comp z contDiffWithinAt_snd fun w hw => hw.2.2)
  exact ContDiffWithinAt.comp (g := f) (t := side J.carrier E) z
    (h (z.1,χ.symm z.2) ⟨hz.1.1,mem_univ _⟩) h2 fun w hw => ⟨hw.1.1,mem_univ _⟩

namespace BufferSlab

variable {S Λ A : ℝ} (B : BufferSlab S Λ) (ρ : ℝ) {θ : Sphere} (a : AngularBasis θ)

variable (θ) in
/-- The transported cutoff `ϑ_ω(t,x) = β(|Ψ_{t,ω}(x) - Ψ_{0,ω}(0)|²/ρ²)`. -/
def transportCut (p : ℝ × Space) : ℝ := profile (‖Ψ B.u p.1 θ p.2 - Ψ B.u 0 θ 0‖^2/ρ^2)

/-- The radius `ρ = a(r+√Λ)` with `a = A√Λ`. -/
def cutRadius (A Λ r : ℝ) : ℝ := A*√Λ*(r + √Λ)

variable (θ) in
/-- The values lie in `[0,1]`. -/
theorem transportCut_mem (p : ℝ × Space) : B.transportCut ρ θ p ∈ Icc (0:ℝ) 1 := profile_mem _

/-- The Cartesian coordinates `(u,y₀,y₁)` of the optical map in an orthonormal basis. -/
def opticalCoord (p : ℝ × Space) : Space := labelIso a (Ψ B.u p.1 θ p.2)

theorem opticalCoord_sub (p q : ℝ × Space) : ‖B.opticalCoord a p - B.opticalCoord a q‖ =
    ‖Ψ B.u p.1 θ p.2 - Ψ B.u q.1 θ q.2‖ := by
  rw [opticalCoord,opticalCoord,← map_sub]
  exact (labelIso a).norm_map _

theorem transportCut_coord (p : ℝ × Space) :
    B.transportCut ρ θ p = radialCut ρ (B.opticalCoord a p - B.opticalCoord a (0,0)) := by
  rw [radialCut,B.opticalCoord_sub a p (0,0)]
  rfl

namespace Charts

variable {B ρ} (h : B.Charts A) {t : ℝ}
include h

theorem cutRadius_pos {r : ℝ} (hr : 0 < r) : 0 < cutRadius A Λ r :=
  mul_pos (mul_pos (zero_lt_one.trans_le h.one_le) (Real.sqrt_pos.mpr B.Λ_pos))
    (add_pos_of_pos_of_nonneg hr (Real.sqrt_nonneg _))

theorem opticalCoord_smooth : Slab.Smooth (Icc 0 S) (B.opticalCoord a) := fun z hz =>
  ((h.slices θ).smooth z hz).postcomp hz isOpen_univ (mem_univ _)
    (labelIso a).contDiff.contDiffOn

/-- On the transported labels the coordinates are `(v,y₀,y₁)`. -/
theorem opticalCoord_chart (ht : t ∈ Icc 0 S) (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    B.opticalCoord a (t,B.chart a (t,z)) = join z :=
  (congrArg (labelIso a) (h.right θ ht (label a z))).trans ((labelIso a).apply_symm_apply (join z))

theorem chart_opticalCoord (ht : t ∈ Icc 0 S) (x : Space) :
    B.chart a (t,join.symm (B.opticalCoord a (t,x))) = x := by
  have h1 : label a (join.symm (B.opticalCoord a (t,x))) = Ψ B.u t θ x := by
    change (labelIso a).symm (join (join.symm (labelIso a (Ψ B.u t θ x)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply,(labelIso a).symm_apply_apply]
  exact (congrArg (fun w => B.X θ (t,w)) h1).trans (h.left θ ht x)

variable (θ) in
/-- The cutoff is smooth on the slab, with local smooth extensions at the caps. -/
theorem transportCut_smooth : Slab.Smooth (Icc 0 S) (B.transportCut ρ θ) := fun z hz => by
  let a : AngularBasis θ := PhaseSlab.planeBasis θ
  have h1 : B.transportCut ρ θ =
      (fun w : Space => radialCut ρ (w - B.opticalCoord a (0,0))) ∘ B.opticalCoord a :=
    funext fun p => B.transportCut_coord ρ a p
  rw [h1]
  exact (h.opticalCoord_smooth a z hz).postcomp hz isOpen_univ (mem_univ _)
    (radialCut_smooth.comp (contDiff_id.sub contDiff_const)).contDiffOn

/-- In the transported labels the cutoff does not depend on the time. -/
theorem transportCut_chart (ht : t ∈ Icc 0 S) (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    B.transportCut ρ θ (t,B.chart a (t,z)) = radialCut ρ (join z - B.opticalCoord a (0,0)) := by
  rw [B.transportCut_coord ρ a,h.opticalCoord_chart a ht]

variable (θ) in
/-- The cutoff is constant along the rays, `nLϑ_ω = 0`. -/
theorem transportCut_transport {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    diff (Time.Domain.closedInterval B.pos) (B.transportCut ρ θ) p
      (B.slab.n p • B.phase.L p θ) = 0 := by
  obtain ⟨t,x⟩ := p
  have ht : t ∈ Icc 0 S := hp
  let a : AngularBasis θ := PhaseSlab.planeBasis θ
  obtain ⟨z,hz⟩ : ∃ z, B.chart a (t,z) = x := ⟨_,h.chart_opticalCoord a ht x⟩
  have h2 : HasDerivWithinAt (fun s => (s,B.chart a (s,z)))
      (B.slab.n (t,B.chart a (t,z)) • B.phase.L (t,B.chart a (t,z)) θ) (Icc 0 S) t :=
    (h.optical_rays θ).2.2.2.2 t ht (label a z)
  rw [← hz]
  have h1 : HasFDerivWithinAt (B.transportCut ρ θ)
      (diff (Time.Domain.closedInterval B.pos) (B.transportCut ρ θ) (t,B.chart a (t,z)))
      (side (Icc 0 S) Space) (t,B.chart a (t,z)) :=
    (((h.transportCut_smooth θ (t,_) ⟨ht,mem_univ _⟩).regular
      ⟨ht,mem_univ _⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h3 := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s,B.chart a (s,z))) t h1 h2
    fun s hs => ⟨hs,mem_univ _⟩
  have h4 : HasDerivWithinAt (B.transportCut ρ θ ∘ fun s => (s,B.chart a (s,z))) 0 (Icc 0 S) t :=
    (hasDerivWithinAt_const t (Icc 0 S) (radialCut ρ (join z - B.opticalCoord a (0,0)))).congr
      (fun s hs => h.transportCut_chart a hs z) (h.transportCut_chart a ht z)
  exact ((uniqueDiffOn_Icc B.pos) t ht).eq_deriv _ h3 h4

variable (θ) in
/-- The cutoff is one on the slab over the ball of radius `r`. -/
theorem transportCut_one {r : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 S) {x : Space} (hx : ‖x‖ ≤ r) :
    B.transportCut (cutRadius A Λ r) θ (t,x) = 1 := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  obtain ⟨y,hy⟩ : ∃ y, y = Ψ B.u t θ x := ⟨_,rfl⟩
  have h1 := h.X_sub θ ht y
  rw [hy,h.left θ ht x,← hy] at h1
  have h2 : ‖B.X θ (0,y)‖ ≤ r + √Λ := by
    have h3 : √Λ * t ≤ √Λ := mul_le_of_le_one_right (Real.sqrt_nonneg _) (ht.2.trans B.S_le)
    have h4 := norm_sub_norm_le (B.X θ (0,y)) x
    rw [norm_sub_rev] at h4
    linarith
  have h3 := h.lipschitz h0 θ (B.X θ (0,y)) 0
  rw [h.right θ h0,sub_zero,hy] at h3
  refine radialCut_one (z := Ψ B.u t θ x - Ψ B.u 0 θ 0) (h.cutRadius_pos hr) (h3.trans ?_)
  rw [← hy]
  exact mul_le_mul_of_nonneg_left h2
    (mul_nonneg (zero_le_one.trans h.one_le) (Real.sqrt_nonneg _))

section Support

variable (hρ : 0 < ρ)
include hρ

variable (θ) in
/-- On the support of the cutoff at the initial time the labels lie in the closed ball of radius
`2ρ` about `Ψ_{0,ω}(0)`. -/
theorem transportCut_support_labels {x : Space}
    (hx : x ∈ tsupport fun x => B.transportCut ρ θ (0,x)) :
    ‖Ψ B.u 0 θ x - Ψ B.u 0 θ 0‖ ≤ 2*ρ := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  let a : AngularBasis θ := PhaseSlab.planeBasis θ
  have hc : Continuous fun x => B.opticalCoord a (0,x) :=
    ((h.opticalCoord_smooth a).spatial h0).continuous
  have hs : IsClosed {x : Space | ‖B.opticalCoord a (0,x) - B.opticalCoord a (0,0)‖ ≤ 2*ρ} :=
    isClosed_le (hc.sub continuous_const).norm continuous_const
  rw [← B.opticalCoord_sub a (0,x) (0,0)]
  have hi : (Function.support fun x => B.transportCut ρ θ (0,x)) ⊆
      {x : Space | ‖B.opticalCoord a (0,x) - B.opticalCoord a (0,0)‖ ≤ 2*ρ} := fun x hx =>
    not_lt.mp fun hn => hx ((B.transportCut_coord ρ a (0,x)).trans (radialCut_zero hρ hn))
  exact closure_minimal hi hs hx

variable (θ) in
/-- The initial support lies in the ball of radius `2aρ`. -/
theorem transportCut_support : (tsupport fun x => B.transportCut ρ θ (0,x)) ⊆
    Metric.closedBall (0:Space) (2*(A*√Λ)*ρ) := fun x hx => by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have h1 := h.inverse_lipschitz h0 θ (Ψ B.u 0 θ x) (Ψ B.u 0 θ 0)
  rw [h.left θ h0,h.left θ h0,sub_zero] at h1
  rw [mem_closedBall_zero_iff]
  refine h1.trans ((mul_le_mul_of_nonneg_left (h.transportCut_support_labels θ hρ hx)
    (mul_nonneg (zero_le_one.trans h.one_le) (Real.sqrt_nonneg _))).trans_eq ?_)
  ring

variable (θ) in
/-- The covector labels of the initial support lie in the disk of radius `2ρ` about the cotangent
projection of `Ψ_{0,ω}(0)`. -/
theorem transportCut_disk {x : Space} (hx : x ∈ tsupport fun x => B.transportCut ρ θ (0,x)) :
    ‖(Ψ B.u 0 θ x).snd - (Ψ B.u 0 θ 0).snd‖ ≤ 2*ρ := by
  refine le_trans ?_ (h.transportCut_support_labels θ hρ hx)
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (Ψ B.u 0 θ x - Ψ B.u 0 θ 0)
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg (Ψ B.u 0 θ x - Ψ B.u 0 θ 0)))
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h1.symm

variable (θ) in
/-- On every initial section the support has area at most `16A²ρ²`. -/
theorem transportCut_area (v : ℝ) : PhaseSlab.sectionArea B.phase 0 v θ
    (tsupport fun x => B.transportCut ρ θ (0,x)) ≤ ENNReal.ofReal (16*A^2*ρ^2) := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have hA : 0 < A := zero_lt_one.trans_le h.one_le
  let a : AngularBasis θ := PhaseSlab.planeBasis θ
  let y₀ : EuclideanSpace ℝ (Fin 2) := (join.symm (B.opticalCoord a (0,0))).2
  have hU : MeasurableSet (tsupport fun x => B.transportCut ρ θ (0,x)) :=
    (isClosed_tsupport _).measurableSet
  have hs : ∀ y, B.chart a (0,(v,y)) ∈ (tsupport fun x => B.transportCut ρ θ (0,x)) →
      y ∈ Metric.closedBall y₀ (2*ρ) := fun y hy => by
    have h1 := h.transportCut_support_labels θ hρ hy
    rw [← B.opticalCoord_sub a (0,_) (0,0),h.opticalCoord_chart a h0] at h1
    rw [mem_closedBall_iff_norm]
    refine le_trans ?_ h1
    have h2 := NormalizedPhase.join_norm (join.symm (join (v,y) - B.opticalCoord a (0,0)))
    rw [ContinuousLinearEquiv.apply_symm_apply,map_sub,
      ContinuousLinearEquiv.symm_apply_apply] at h2
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h2.symm
  rw [← lintegral_indicator_one hU,h.lintegral_section a h0 v (measurable_one.indicator hU)]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (A^2) * (Metric.closedBall y₀ (2*ρ)).indicator 1 y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : B.chart a (0,(v,y)) ∈ (tsupport fun x => B.transportCut ρ θ (0,x))
        · rw [indicator_of_mem hy,indicator_of_mem (hs y hy)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (h.areaDensity_bounds a h0 (v,y)).2.2) le_rfl
        · rw [indicator_of_notMem hy,mul_zero]
          exact bot_le
    _ = ENNReal.ofReal (A^2) * (ENNReal.ofReal (2*ρ) ^ 2 * ENNReal.ofReal Real.pi) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
          EuclideanSpace.volume_closedBall_fin_two]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left Real.pi_le_four (by positivity : 0 ≤ A^2*ρ^2)]

/-- In the planar labels of every section the first and second derivatives of the cutoff are at
most `4b₁/ρ` and `(2b₁+16b₂)/ρ²`. -/
theorem transportCut_derivatives (ht : t ∈ Icc 0 S) (v : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fun y => B.transportCut ρ θ (t,B.chart a (t,(v,y)))) y‖ ≤ 4*bound 1/ρ ∧
      ‖fderiv ℝ (fderiv ℝ fun y => B.transportCut ρ θ (t,B.chart a (t,(v,y)))) y‖ ≤
        (2*bound 1 + 16*bound 2)/ρ^2 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space := join.toContinuousLinearMap.comp (.inr ℝ ℝ _)
  have hL (w : EuclideanSpace ℝ (Fin 2)) : ‖L w‖ ≤ ‖w‖ := by
    have h1 := NormalizedPhase.join_norm (0,w)
    rw [show ((0:ℝ),w).1 = 0 from rfl,zero_pow two_ne_zero,zero_add] at h1
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h1.le (norm_nonneg w))
  have he : (fun y => B.transportCut ρ θ (t,B.chart a (t,(v,y)))) =
      fun y => radialCut ρ (join (v,0) - B.opticalCoord a (0,0) + L y) := funext fun y => by
    rw [h.transportCut_chart a ht]
    have h1 : join (v,y) = join (v,0) + L y := by
      change _ = _ + join (0,y)
      rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
    rw [h1,sub_add_eq_add_sub]
  rw [he]
  exact radialCut_affine hρ _ L hL y

end Support
end Charts
end BufferSlab
end Curvature.Optical.Buffer
