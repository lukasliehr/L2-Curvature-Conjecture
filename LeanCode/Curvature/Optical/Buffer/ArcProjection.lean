import Curvature.Optical.Buffer.ArcCalculus
import Curvature.Optical.Buffer.Geometry

/-!
# Projection to a level along the arc

For `st:a19-optical-buffer:freezing`, step 1. The point `Ψ_ϑ⁻¹(s,y_ϑ(q))` lies on the level s of
`u_ϑ` and has the planar labels of q. For `ϑ = γ(τ)` and the parallel frame it is smooth in τ, and
differentiation of the chart equation bounds its velocity by `2AB`. If `|s - u_ϑ(q)| < 1` the point
stays in the buffer ball. The projection of a level of `u_ω` to a level of `u_ϑ` changes the areas
by at most `2A⁴`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Metric (closedBall)
open NormalData (Ψ)
open NormalizedPhase (AngularBasis join label label_norm)
open PhaseSlab (roundH sectionArea)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The components of a covector in an orthonormal basis have the same length. -/
theorem planar_norm {θ : Sphere} (a : AngularBasis θ) (T : planeAt θ →L[ℝ] ℝ) {w : R₂}
    (hw : ∀ i, w i = T (a i)) : ‖w‖ = ‖T‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,hw,hw,NormalizedPhase.dual_norm_sq a]

theorem label_le {θ : Sphere} (a : AngularBasis θ) (z : ℝ × R₂) :
    ‖label a z‖ ≤ |z.1| + ‖z.2‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [label_norm]
  nlinarith [sq_abs z.1,mul_nonneg (abs_nonneg z.1) (norm_nonneg z.2)]

private theorem component_deriv {M : ℝ → R₂} {M' : R₂} {τ c : ℝ} {i : Fin 2}
    (hM : HasDerivAt M M' τ) (h : HasDerivAt (fun s => M s i) c τ) : M' i = c :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt τ hM).unique h

private theorem fst_deriv {M : ℝ → ℝ × R₂} {M' : ℝ × R₂} {τ : ℝ} (h : HasDerivAt M M' τ) :
    HasDerivAt (fun s => (M s).1) M'.1 τ :=
  (ContinuousLinearMap.fst ℝ ℝ R₂).hasFDerivAt.comp_hasDerivAt τ h

private theorem snd_deriv {M : ℝ → ℝ × R₂} {M' : ℝ × R₂} {τ : ℝ} (h : HasDerivAt M M' τ) :
    HasDerivAt (fun s => (M s).2) M'.2 τ :=
  (ContinuousLinearMap.snd ℝ ℝ R₂).hasFDerivAt.comp_hasDerivAt τ h

theorem diffeo_invertible {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : E ≃ₘ[ℝ] V) (x : E) :
    (fderiv ℝ e x).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ e x) (fderiv ℝ e.symm (e x))
    (fun w => ?_) fun w => ?_,rfl⟩
  · exact fderiv_symm e.symm x w
  · have h1 := fderiv_symm e (e x) w
    rwa [e.symm_apply_apply] at h1

namespace BufferSlab

variable {S Λ A : ℝ} (B : BufferSlab S Λ) {θ : Sphere} (a : AngularBasis θ)

/-- The point `Ψ_{t,ϑ}⁻¹(s,y_ϑ(q))` with level s and the planar labels of q. -/
def levelPoint (s : ℝ) (p : ℝ × Space) : Space := B.chart a (p.1,(s,B.planar a p))

end BufferSlab

namespace BufferSlab.Charts

variable {S Λ A : ℝ} {B : BufferSlab S Λ} (hB : B.Charts A) {t : ℝ} {θ : Sphere}
    (a : AngularBasis θ)
include hB

theorem levelPoint_continuousOn : ContinuousOn (fun z : ℝ × (ℝ × Space) => B.levelPoint a z.1 z.2)
    (univ ×ˢ (Icc 0 S ×ˢ univ)) := by
  have h1 : ContinuousOn (fun p : ℝ × Space => B.planar a p) (Icc 0 S ×ˢ univ) :=
    continuous_snd.comp_continuousOn ((label a).symm.continuous.comp_continuousOn
      (hB.optical_contDiffOn (θ := θ)).continuousOn)
  have h2 : ContinuousOn (fun z : ℝ × (ℝ × Space) => (z.2.1,label a (z.1,B.planar a z.2)))
      (univ ×ˢ (Icc 0 S ×ˢ univ)) :=
    (continuous_snd.fst).continuousOn.prodMk ((label a).continuous.comp_continuousOn
      (continuous_fst.continuousOn.prodMk (h1.comp continuous_snd.continuousOn fun z hz => hz.2)))
  exact (hB.X_contDiffOn (θ := θ)).continuousOn.comp h2 fun z hz => ⟨hz.2.1,mem_univ _⟩

variable (ht : t ∈ Icc 0 S)
include ht

theorem levelPoint_labels (s : ℝ) (x : Space) : B.u (t,B.levelPoint a s (t,x),θ) = s ∧
    B.planar a (t,B.levelPoint a s (t,x)) = B.planar a (t,x) :=
  ⟨hB.u_chart a ht _,hB.planar_chart ht a _⟩

theorem levelPoint_self (x : Space) : B.levelPoint a (B.u (t,x,θ)) (t,x) = x :=
  hB.chart_planar ht a x

/-- At fixed labels `y_ϑ` the point moves with speed at most A in the level. -/
theorem levelPoint_deriv (s : ℝ) (x : Space) : ∃ w : Space,
    HasDerivAt (fun s => B.levelPoint a s (t,x)) w s ∧
      B.slab.length (t,B.levelPoint a s (t,x)) w ≤ A := by
  have hc := ((hB.chart_smooth a).spatial ht).differentiable (by simp) (s,B.planar a (t,x))
  refine ⟨_,HasFDerivAt.comp_hasDerivAt (l := fun z => B.chart a (t,z)) s hc.hasFDerivAt
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (B.planar a (t,x)))),?_⟩
  refine (hB.inverse t ht θ _ _).trans (mul_le_of_le_one_right (zero_le_one.trans hB.one_le) ?_)
  refine (congrArg norm (hB.label_deriv a ht (s,B.planar a (t,x)) (1,0))).trans_le
    ((label_le a _).trans_eq ?_)
  rw [abs_one,norm_zero,add_zero]

theorem levelPoint_contDiff (x : Space) : ContDiff ℝ ∞ fun s => B.levelPoint a s (t,x) :=
  ((hB.chart_smooth a).spatial ht).comp (contDiff_id.prodMk contDiff_const)

/-- The projection of a level of `u_ω` to a level of `u_ϑ` along the planar labels changes the
areas by at most `2A⁴`. -/
theorem levelPoint_lintegral {α : Sphere} (hd : ‖(θ:Space) - α‖ ≤ (64*A^9)⁻¹) (v s : ℝ)
    {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (B.levelPoint a s (t,x)) ∂sectionArea B.phase t v α ≤
      ENNReal.ofReal (2*A^4) * ∫⁻ x, f x ∂sectionArea B.phase t s θ := by
  have hA := zero_lt_one.trans_le hB.one_le
  have hs : Continuous fun x => B.levelPoint a s (t,x) := by
    have h1 := (hB.levelPoint_continuousOn a).comp
      (f := fun x : Space => (s,(t,x))) (by fun_prop) (s := univ)
      fun x _ => ⟨mem_univ _,ht,mem_univ _⟩
    exact continuousOn_univ.mp h1
  obtain ⟨Y,-,hY,-,h1⟩ := hB.graph_lintegral ht a hd v
  obtain ⟨Z,-,hZ,-,h2⟩ := hB.graph_lintegral ht a (ν := θ) (by
    rw [sub_self,norm_zero]
    positivity) s
  have h3 (y : R₂) : B.levelPoint a s (t,Y y) = Z y := by
    have h4 := hB.chart_planar ht a (Z y)
    rw [(hZ y).1,(hZ y).2] at h4
    rw [BufferSlab.levelPoint,(hY y).2]
    exact h4
  have h4 := (h1 _ (hf.comp hs.measurable)).2
  simp only [Function.comp_apply,h3] at h4
  have h5 : ∫⁻ y, f (Z y) ≤ ENNReal.ofReal (A^2) * ∫⁻ x, f x ∂sectionArea B.phase t s θ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (h2 f hf).1 (ENNReal.ofReal (A^2)))
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one,one_mul]
  refine h4.trans ((mul_le_mul_right h5 _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end BufferSlab.Charts

namespace BufferSlab.Charts

variable {S Λ A : ℝ} {B : BufferSlab S Λ} (hB : B.Charts A) {t : ℝ} (ht : t ∈ Icc 0 S)
    {α ν : Sphere} (h : ShortPair α ν)
include ht

theorem phase_angle (x : Space) : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ fun θ => B.u (t,x,θ) := fun θ =>
  PhaseSlab.phase_smooth B.phase (p := (t,x)) ht (mem_univ θ)

/-- The labels in the parallel frame are smooth in the arc parameter and the point. -/
theorem arcLabels_smooth : ContDiff ℝ ∞ fun z : ℝ × Space =>
    (B.u (t,z.2,h.arc z.1),B.planar (h.basis z.1) (t,z.2)) := by
  obtain ⟨h1,h2⟩ := h.smooth_along (B.phase_joint ht)
  refine h1.prodMk (contDiff_euclidean.mpr fun i => ?_)
  simp only [BufferSlab.planar_apply]
  exact h2 i

include hB

theorem arcLabels_invertible (τ : ℝ) (x : Space) : (fderiv ℝ (fun x : Space =>
    (B.u (t,x,h.arc τ),B.planar (h.basis τ) (t,x))) x).IsInvertible := by
  obtain ⟨e,-,he⟩ := NormalizedPhase.cut_slice (h.basis τ) (hB.slices (h.arc τ)) ht
  have h1 : (fun x => (B.u (t,x,h.arc τ),B.planar (h.basis τ) (t,x))) = e.symm :=
    funext fun x => (B.labels_eq (h.basis τ) (t,x)).symm.trans (he x).symm
  rw [h1]
  exact diffeo_invertible e.symm x

theorem arcChart_smooth : ContDiff ℝ ∞ fun z : ℝ × (ℝ × R₂) => B.chart (h.basis z.1) (t,z.2) :=
  family_inverse join (F := fun z : ℝ × Space =>
      (B.u (t,z.2,h.arc z.1),B.planar (h.basis z.1) (t,z.2)))
    (arcLabels_smooth ht h) (σ := fun τ z => B.chart (h.basis τ) (t,z))
    (fun τ x => hB.chart_planar ht (h.basis τ) x)
    (fun τ z => Prod.ext (hB.u_chart (h.basis τ) ht z) (hB.planar_chart ht (h.basis τ) z))
    fun τ x => hB.arcLabels_invertible ht h τ x

theorem arcPoint_smooth (v : ℝ) (x : Space) :
    ContDiff ℝ ∞ fun τ => B.levelPoint (h.basis τ) v (t,x) := by
  have h0 : ContDiff ℝ ∞ fun τ : ℝ => (B.u (t,x,h.arc τ),B.planar (h.basis τ) (t,x)) :=
    ContDiff.comp (g := fun z : ℝ × Space => (B.u (t,z.2,h.arc z.1),B.planar (h.basis z.1) (t,z.2)))
      (f := fun τ : ℝ => (τ,x)) (arcLabels_smooth ht h) (contDiff_id.prodMk contDiff_const)
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => (τ,(v,B.planar (h.basis τ) (t,x))) :=
    contDiff_id.prodMk (contDiff_const.prodMk (contDiff_snd.comp h0))
  exact ContDiff.comp (g := fun z : ℝ × (ℝ × R₂) => B.chart (h.basis z.1) (t,z.2))
    (f := fun τ : ℝ => (τ,(v,B.planar (h.basis τ) (t,x)))) (hB.arcChart_smooth ht h) h1

/-- The velocity of the projection along the arc. The derivative of the labels at the fixed point q
and that of the label map at the moving point are both bounded by the angular jets of the phase. -/
theorem arcPoint_deriv (v : ℝ) (x : Space) {b τ : ℝ}
    (h0 : ‖roundH (fun θ => B.u (t,x,θ)) (h.arc τ)‖ ≤ b)
    (h1 : ‖angularD (fun θ => B.u (t,B.levelPoint (h.basis τ) v (t,x),θ)) (h.arc τ)‖ +
      ‖roundH (fun θ => B.u (t,B.levelPoint (h.basis τ) v (t,x),θ)) (h.arc τ)‖ ≤ b) :
    B.slab.length (t,B.levelPoint (h.basis τ) v (t,x))
      (deriv (fun τ => B.levelPoint (h.basis τ) v (t,x)) τ) ≤ 2*A*b := by
  obtain ⟨q,hq⟩ : ∃ q, q = fun τ => B.levelPoint (h.basis τ) v (t,x) := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F, F = fun z : ℝ × Space =>
    (B.u (t,z.2,h.arc z.1),B.planar (h.basis z.1) (t,z.2)) := ⟨_,rfl⟩
  have hFs : ContDiff ℝ ∞ F := hF ▸ arcLabels_smooth ht h
  have hqs : ContDiff ℝ ∞ q := hq ▸ hB.arcPoint_smooth ht h v x
  have hd := (hFs.differentiable (by simp) (τ,q τ)).hasFDerivAt
  have hqd := (hqs.differentiable (by simp) τ).hasDerivAt
  obtain ⟨D,hD⟩ : ∃ D, D = fderiv ℝ F (τ,q τ) := ⟨_,rfl⟩
  rw [← hD] at hd
  have k1 := HasFDerivAt.comp_hasDerivAt (l := F) τ hd ((hasDerivAt_id τ).prodMk hqd)
  have k2 := HasFDerivAt.comp_hasDerivAt (l := F) τ hd
    ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (q τ)))
  have hq1 (s : ℝ) : F (s,q s) = (v,B.planar (h.basis s) (t,x)) := by
    rw [hF,hq]
    obtain ⟨h3,h4⟩ := hB.levelPoint_labels (h.basis s) ht v x
    exact Prod.ext h3 h4
  have hq2 (s : ℝ) (y : Space) : F (s,y) = (B.u (t,y,h.arc s),B.planar (h.basis s) (t,y)) := by
    rw [hF]
  rw [show F ∘ (fun s => (id s,q s)) = fun s => (v,B.planar (h.basis s) (t,x))
    from funext hq1] at k1
  rw [show F ∘ (fun s => (id s,q τ)) = fun s => (B.u (t,q τ,h.arc s),B.planar (h.basis s) (t,q τ))
    from funext fun s => hq2 s (q τ)] at k2
  have hH (y : Space) (i : Fin 2) : HasDerivAt (fun s => B.planar (h.basis s) (t,y) i)
      (roundH (fun θ => B.u (t,y,θ)) (h.arc τ) (h.basis τ 0) (h.basis τ i)) τ := by
    simp only [BufferSlab.planar_apply]
    exact h.frame_deriv (phase_angle ht y) i
  have hu : HasDerivAt (fun s => B.u (t,q τ,h.arc s))
      (angularD (fun θ => B.u (t,q τ,θ)) (h.arc τ) (h.basis τ 0)) τ := by
    have h3 := h.hasDeriv_along ((B.phase_joint ht).of_le (by simp)) (hasDerivAt_const τ (q τ))
    rwa [map_zero,zero_add] at h3
  have hn : ‖h.basis τ 0‖ = 1 := (h.basis τ).orthonormal.1 0
  have hT (y : Space) : ‖roundH (fun θ => B.u (t,y,θ)) (h.arc τ) (h.basis τ 0)‖ ≤
      ‖roundH (fun θ => B.u (t,y,θ)) (h.arc τ)‖ := by
    refine ((roundH (fun θ => B.u (t,y,θ)) (h.arc τ)).le_opNorm (h.basis τ 0)).trans_eq ?_
    rw [hn,mul_one]
  have e1 : (D (1,deriv q τ)).1 = 0 := (fst_deriv k1).unique (hasDerivAt_const τ v)
  have e2 : ‖(D (1,deriv q τ)).2‖ ≤ b := by
    rw [planar_norm (h.basis τ) (roundH (fun θ => B.u (t,x,θ)) (h.arc τ) (h.basis τ 0))
      fun i => component_deriv (snd_deriv k1) (hH x i)]
    exact (hT x).trans h0
  have e3 : |(D (1,0)).1| ≤ ‖angularD (fun θ => B.u (t,q τ,θ)) (h.arc τ)‖ := by
    rw [(fst_deriv k2).unique hu]
    refine ((angularD (fun θ => B.u (t,q τ,θ)) (h.arc τ)).le_opNorm (h.basis τ 0)).trans_eq ?_
    rw [hn,mul_one]
  have e4 : ‖(D (1,0)).2‖ ≤ ‖roundH (fun θ => B.u (t,q τ,θ)) (h.arc τ)‖ := by
    rw [planar_norm (h.basis τ) (roundH (fun θ => B.u (t,q τ,θ)) (h.arc τ) (h.basis τ 0))
      fun i => component_deriv (snd_deriv k2) (hH (q τ) i)]
    exact hT (q τ)
  have e5 : D (0,deriv q τ) = D (1,deriv q τ) - D (1,0) := by
    rw [← map_sub]
    simp
  have e6 : fderiv ℝ (Ψ B.u t (h.arc τ)) (q τ) (deriv q τ) =
      label (h.basis τ) (D (0,deriv q τ)) := by
    have h3 := HasFDerivAt.comp (g := F) (f := fun y : Space => (τ,y)) (q τ) hd
      (hasFDerivAt_prodMk_right τ (q τ))
    have h4 := (label (h.basis τ)).hasFDerivAt.comp (q τ) h3
    have h5 : label (h.basis τ) ∘ (F ∘ fun y : Space => (τ,y)) = Ψ B.u t (h.arc τ) :=
      funext fun y => by
        rw [Function.comp_apply,Function.comp_apply,hq2,← B.labels_eq (h.basis τ) (t,y),
          (label (h.basis τ)).apply_symm_apply]
    rw [h5] at h4
    rw [h4.fderiv]
    rfl
  have hA := zero_lt_one.trans_le hB.one_le
  have hq3 : B.levelPoint (h.basis τ) v (t,x) = q τ := by rw [hq]
  rw [hq3] at h1 ⊢
  rw [← hq]
  refine (hB.inverse t ht (h.arc τ) (q τ) (deriv q τ)).trans ?_
  have e7 : ‖fderiv ℝ (Ψ B.u t (h.arc τ)) (q τ) (deriv q τ)‖ ≤ 2*b := by
    rw [e6,e5]
    refine (label_le _ _).trans ?_
    rw [Prod.fst_sub,Prod.snd_sub,e1,zero_sub,abs_neg]
    linarith [_root_.norm_sub_le (D (1,deriv q τ)).2 (D (1,0)).2]
  calc _ ≤ A * (2*b) := mul_le_mul_of_nonneg_left e7 hA.le
    _ = 2*A*b := by ring

end BufferSlab.Charts

namespace BufferInput

variable {S Λ A I₀ C η R : ℝ} (Q : BufferInput S Λ A I₀ C η R) {t : ℝ} (ht : t ∈ Icc 0 S)
include ht

/-- Points with the planar labels of a point of `B_r` and a level at distance less than one lie in
the ball `B_{r₁}`. -/
theorem levelPoint_mem {θ : Sphere} (a : AngularBasis θ) {x : Space}
    (hx : x ∈ closedBall (0:Space) (3*R)) {s : ℝ} (hs : |s - Q.u (t,x,θ)| < 1) :
    Q.levelPoint a s (t,x) ∈ closedBall (0:Space) (radiusOne A Λ R) := by
  obtain ⟨-,h1,h2⟩ := Q.opticalBall_spec ht θ
  refine h2 (h1 (Metric.mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hx,?_⟩))
  have h3 : Ψ Q.u t θ (Q.levelPoint a s (t,x)) = label a (s,Q.planar a (t,x)) :=
    Q.charts.right θ ht _
  have h4 : Ψ Q.u t θ x = label a (Q.u (t,x,θ),Q.planar a (t,x)) := by
    rw [← Q.labels_eq a (t,x),(label a).apply_symm_apply]
  rw [dist_eq_norm,h3,h4,← map_sub,Prod.mk_sub_mk,sub_self]
  refine (label_le a _).trans_lt ?_
  rwa [norm_zero,add_zero]

/-- Along the arc the phase at a point of `B_{r₂}` changes at most at the rate B. -/
theorem arc_phase {α ν : Sphere} (h : ShortPair α ν) {x : Space}
    (hx : x ∈ closedBall (0:Space) (radiusTwo A Λ R)) {τ : ℝ} (hτ : 0 ≤ τ) :
    |Q.u (t,x,h.arc τ) - Q.u (t,x,α)| ≤ BufferSlab.phaseConst A Λ I₀ (3*R) * τ := by
  have h1 (s : ℝ) : HasDerivAt (fun s => Q.u (t,x,h.arc s))
      (angularD (fun θ => Q.u (t,x,θ)) (h.arc s) (h.basis s 0)) s := by
    have h3 := h.hasDeriv_along ((Q.phase_joint ht).of_le (by simp)) (hasDerivAt_const s x)
    rwa [map_zero,zero_add] at h3
  have h2 (s : ℝ) : ‖angularD (fun θ => Q.u (t,x,θ)) (h.arc s) (h.basis s 0)‖ ≤
      BufferSlab.phaseConst A Λ I₀ (3*R) := by
    refine ((angularD (fun θ => Q.u (t,x,θ)) (h.arc s)).le_opNorm (h.basis s 0)).trans ?_
    rw [(h.basis s).orthonormal.1 0,mul_one]
    have h3 := Q.phase_bound (p := (t,x)) ⟨ht,hx⟩ (h.arc s)
    linarith [abs_nonneg (Q.u (t,x,h.arc s)),
      norm_nonneg (roundH (fun θ => Q.u (t,x,θ)) (h.arc s))]
  have h3 := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h1 s).hasDerivWithinAt) (fun s _ => h2 s) (left_mem_Icc.mpr hτ)
    (right_mem_Icc.mpr hτ)
  rwa [h.arc_zero,sub_zero,Real.norm_of_nonneg hτ] at h3

end BufferInput
end Curvature.Optical.Buffer
