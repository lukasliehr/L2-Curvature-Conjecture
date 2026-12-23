import Curvature.Optical.Buffer.Rays
import Curvature.Optical.PhaseSlab.PhaseTransport

/-!
# Angular values and comparison arcs in the buffer

Lemma `st:fd093-1:buffer-arcs`. At the cap the phase is `x₀·ω` up to an error of size `I₀` in
`C²(S²)`. Along the rays `u` and `d_ωu` are constant, and the round Hessian has derivative
`nb⁻¹G`, of operator norm at most `A²`. The lower distance comparison gives the enlargement of
the ball.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical

namespace PhaseSlab

open Angular (Sphere Space planeAt)
open Dispersive (angularD)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : Sphere} {f g : Sphere → F}

/-- Angular derivatives of a sum. -/
theorem angular_add (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f θ) (hg : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ g θ) :
    angularD (fun ν => f ν + g ν) θ = angularD f θ + angularD g θ ∧
      roundH (fun ν => f ν + g ν) θ = roundH f θ + roundH g θ := by
  have hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,F × F) ∞ (fun ν => (f ν,g ν)) θ := hf.prodMk_space hg
  let L : F × F →L[ℝ] F := .fst ℝ F F + .snd ℝ F F
  constructor
  · ext v
    exact (angularD_clm L hz v).trans (congrArg₂ (· + ·) (angularD_clm (.fst ℝ F F) hz v).symm
      (angularD_clm (.snd ℝ F F) hz v).symm)
  · ext v e
    exact (roundH_clm L hz v e).trans (congrArg₂ (· + ·) (roundH_clm (.fst ℝ F F) hz v e).symm
      (roundH_clm (.snd ℝ F F) hz v e).symm)

/-- A bilinear form is bounded by its values on unit vectors. -/
theorem norm_le_of_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v e, ‖v‖ = 1 → ‖e‖ = 1 → ‖B v e‖ ≤ C) : ‖B‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_of_unit_norm hC fun v hv =>
    ContinuousLinearMap.opNorm_le_of_unit_norm hC fun e he => h v e hv he

/-- A nonnegative symmetric form is bounded on unit vectors by its quadratic values. -/
theorem abs_le_of_quadratic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {C : ℝ} (hs : ∀ v e, B v e = B e v) (h0 : ∀ v, 0 ≤ B v v)
    (h : ∀ v, B v v ≤ C * ‖v‖^2) {v e : V} (hv : ‖v‖ = 1) (he : ‖e‖ = 1) : |B v e| ≤ C := by
  have h1 := h0 (v + e)
  have h2 := h0 (v - e)
  have h3 := h v
  have h4 := h e
  rw [hv,one_pow,mul_one] at h3
  rw [he,one_pow,mul_one] at h4
  simp only [map_add,map_sub,add_apply,sub_apply,hs e v] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The three jets of `ω ↦ x·ω` are bounded by `|x|`. -/
theorem linear_jets (x : Space) (θ : Sphere) : |⟪x,(θ:Space)⟫| ≤ ‖x‖ ∧
    ‖angularD (fun ν : Sphere => ⟪x,(ν:Space)⟫) θ‖ ≤ ‖x‖ ∧
      ‖roundH (fun ν : Sphere => ⟪x,(ν:Space)⟫) θ‖ ≤ ‖x‖ := by
  have hθ : ‖(θ:Space)‖ = 1 := norm_eq_of_mem_sphere θ
  have h1 : |⟪x,(θ:Space)⟫| ≤ ‖x‖ := (abs_real_inner_le_norm x θ).trans_eq (by rw [hθ,mul_one])
  refine ⟨h1,ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v => ?_,
    norm_le_of_unit (norm_nonneg x) fun v e hv he => ?_⟩
  · rw [angularD_linear]
    exact norm_inner_le_norm x (v:Space)
  · have hv' : ‖(v:Space)‖ = 1 := hv
    have he' : ‖(e:Space)‖ = 1 := he
    have h2 : |⟪(v:Space),(e:Space)⟫| ≤ 1 :=
      (abs_real_inner_le_norm (v:Space) (e:Space)).trans_eq (by rw [hv',he',one_mul])
    rw [roundH_linear,norm_neg,norm_mul]
    exact (mul_le_mul h2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end PhaseSlab

namespace Buffer.BufferSlab

open Angular (Space Sphere ChartPlane planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Initial.SelectedAngular (roundSize secondSize)
open NormalData (Ψ)
open PhaseSlab (roundH)

/-- The radius `r₁ = a(ar+1)+1` with `a = A√Λ`. -/
def innerRadius (A Λ r : ℝ) : ℝ := A*√Λ*(A*√Λ*r + 1) + 1

/-- The radius `r₂ = r₁+2`. -/
def outerRadius (A Λ r : ℝ) : ℝ := innerRadius A Λ r + 2

/-- The bound `B = 1 + 3(r₂+√Λ) + I₀ + 2A²` for the angular values of the phase. -/
def phaseConst (A Λ I₀ r : ℝ) : ℝ := 1 + 3*(outerRadius A Λ r + √Λ) + I₀ + 2*A^2

/-- The largest angle `min{1/4,(64A⁹)⁻¹,(2πaB)⁻¹}`. -/
def angleConst (A Λ I₀ r : ℝ) : ℝ :=
  min (1/4) (min (64*A^9)⁻¹ (2*Real.pi*(A*√Λ)*phaseConst A Λ I₀ r)⁻¹)

variable {S Λ A ε I₀ r t : ℝ} {B : BufferSlab S Λ}

/-- The jets of the seed error add up to at most `I₀`. -/
theorem Aligned.jets (h : B.Aligned ε I₀) (x : Space) (θ : Sphere) :
    |B.u (0,x,θ) - ⟪x,(θ:Space)⟫| +
      ‖angularD (fun ν : Sphere => B.u (0,x,ν) - ⟪x,(ν:Space)⟫) θ‖ +
      ‖roundH (fun ν : Sphere => B.u (0,x,ν) - ⟪x,(ν:Space)⟫) θ‖ ≤ I₀ := by
  let V : Space × Sphere → ℝ := fun z => B.u (0,z.1,z.2) - ⟪z.1,(z.2:Space)⟫
  have h1 : ‖V (x,θ)‖ₑ + ‖Optical.angular V θ x‖ₑ + secondSize V θ x ≤ ENNReal.ofReal I₀ :=
    (add_le_add (add_le_add (le_iSup (fun w => ‖V (x,w)‖ₑ) θ)
      (le_iSup (fun w => ‖Optical.angular V w x‖ₑ) θ))
      (le_iSup (fun w => secondSize V w x) θ)).trans (h.seed x)
  have hs : secondSize V θ x ≠ ⊤ :=
    ((le_add_self.trans h1).trans_lt ENNReal.ofReal_lt_top).ne
  have h2 : ‖roundH (fun ν : Sphere => V (x,ν)) θ‖ ≤ (secondSize V θ x).toReal :=
    PhaseSlab.norm_le_of_unit ENNReal.toReal_nonneg fun v e hv he => by
      rw [← toReal_enorm]
      refine ENNReal.toReal_mono hs ?_
      exact le_iSup₂_of_le v hv (le_iSup₂_of_le e he le_rfl)
  have h3 : ENNReal.ofReal (|V (x,θ)| + ‖Optical.angular V θ x‖ +
      ‖roundH (fun ν : Sphere => V (x,ν)) θ‖) ≤ ENNReal.ofReal I₀ := by
    refine le_trans ?_ h1
    rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _),
      ENNReal.ofReal_add (abs_nonneg _) (norm_nonneg _),← Real.norm_eq_abs,ofReal_norm,
      ofReal_norm]
    exact add_le_add_right (ENNReal.ofReal_le_of_le_toReal h2) _
  exact (ENNReal.ofReal_le_ofReal_iff h.nonneg).mp h3

namespace Charts

variable (h : B.Charts A)
include h

theorem scale_one_le : 1 ≤ A*√Λ := by
  have hΛ : 1 ≤ √Λ := Real.one_le_sqrt.mpr B.one_le_Λ
  nlinarith [h.one_le]

/-- The Gram form is bounded by A in the operator norm. -/
theorem G_norm (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) {v e : planeAt θ} (hv : ‖v‖ = 1)
    (he : ‖e‖ = 1) : |B.G (t,x) θ v e| ≤ A :=
  PhaseSlab.abs_le_of_quadratic (B := B.G (t,x) θ)
    (fun v e => by rw [G_apply,G_apply]; exact (B.riemannian ht).symm x _ _)
    (fun v => (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans h.one_le)) (sq_nonneg _)).trans
      (h.G_lower t ht x θ v)) (h.G_upper t ht x θ) hv he

/-- Along the ray through `X(0;y)` the round Hessian changes by at most `A²t`. -/
theorem hessian_ray (ht : t ∈ Icc 0 S) (θ : Sphere) (y : PhaseSpace θ) :
    ‖roundH (fun ν => B.u (t,B.X θ (t,y),ν)) θ - roundH (fun ν => B.u (0,B.X θ (0,y),ν)) θ‖ ≤
      A^2 * t := by
  have hA : 0 ≤ A := zero_le_one.trans h.one_le
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  refine PhaseSlab.norm_le_of_unit (mul_nonneg (sq_nonneg A) ht.1) fun v e hv he => ?_
  have hd (s) (hs : s ∈ Icc 0 S) : HasDerivWithinAt
      (fun r => PhaseSlab.angularHess B.phase θ v e (r,B.X θ (r,y)))
      (B.slab.n (s,B.X θ (s,y)) * ((B.b (s,B.X θ (s,y)) θ)⁻¹ * B.G (s,B.X θ (s,y)) θ v e))
      (Icc 0 S) s := by
    have h1 := (h.rays θ (B.u (0,B.X θ (0,y),θ))).hasDeriv hs (x := B.X θ (0,y)) rfl
      (PhaseSlab.smooth_hessian B.phase θ v e)
    have hf (r) : (h.rays θ (B.u (0,B.X θ (0,y),θ))).flow (r,B.X θ (0,y)) = B.X θ (r,y) := by
      change B.X θ (r,Ψ B.u 0 θ (B.X θ (0,y))) = _
      rw [h.right θ h0]
    simp only [hf] at h1
    refine h1.congr_deriv (congrArg _ ?_)
    exact PhaseSlab.outgoing_hess B.phase (p := (s,B.X θ (s,y))) hs v e
  have hb (s) (hs : s ∈ Icc 0 S) :
      ‖B.slab.n (s,B.X θ (s,y)) * ((B.b (s,B.X θ (s,y)) θ)⁻¹ * B.G (s,B.X θ (s,y)) θ v e)‖ ≤
        A^2 := by
    obtain ⟨hn,hn'⟩ := B.lapse s hs (B.X θ (s,y))
    have hbl := (h.b_mem s hs (B.X θ (s,y)) θ).1
    have hb0 : 0 < B.b (s,B.X θ (s,y)) θ := (inv_pos.mpr (zero_lt_one.trans_le h.one_le)).trans_le
      hbl
    have hbi : (B.b (s,B.X θ (s,y)) θ)⁻¹ ≤ A := inv_le_of_inv_le₀ (zero_lt_one.trans_le h.one_le) hbl
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (le_trans (by norm_num) hn),
      Real.norm_of_nonneg (inv_pos.mpr hb0).le,Real.norm_eq_abs]
    calc _ ≤ 1 * (A * A) := mul_le_mul hn' (mul_le_mul hbi (h.G_norm hs _ θ hv he) (abs_nonneg _) hA)
          (by positivity) zero_le_one
      _ = A^2 := by ring
  have hm := (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h0 ht
  rwa [sub_zero,Real.norm_of_nonneg ht.1] at hm

/-- On `[0,S] × B_{r₂}` one has `|u| + |d_ωu| + |∇^σd_ωu| ≤ B` with the operator norm of the
Hessian. -/
theorem phase_bound (ha : B.Aligned ε I₀) (ht : t ∈ Icc 0 S) {x : Space}
    (hx : ‖x‖ ≤ outerRadius A Λ r) (θ : Sphere) : |B.u (t,x,θ)| +
      ‖angularD (fun ν => B.u (t,x,ν)) θ‖ + ‖roundH (fun ν => B.u (t,x,ν)) θ‖ ≤
        phaseConst A Λ I₀ r := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  obtain ⟨y,hy⟩ : ∃ y, y = Ψ B.u t θ x := ⟨_,rfl⟩
  have hX : B.X θ (t,y) = x := hy ▸ h.left θ ht x
  obtain ⟨z,hz⟩ : ∃ z, z = B.X θ (0,y) := ⟨_,rfl⟩
  have hΨ : Ψ B.u 0 θ z = Ψ B.u t θ x := hz ▸ (h.right θ h0 y).trans hy
  have hn : ‖z‖ ≤ outerRadius A Λ r + √Λ := by
    have h1 := h.X_sub θ ht y
    rw [hX,← hz] at h1
    have h2 : √Λ * t ≤ √Λ := mul_le_of_le_one_right (Real.sqrt_nonneg _) (ht.2.trans B.S_le)
    have h3 := norm_sub_norm_le z x
    rw [norm_sub_rev] at h3
    linarith
  have hu : B.u (t,x,θ) = B.u (0,z,θ) := (congrArg WithLp.fst hΨ).symm
  have hd : angularD (fun ν => B.u (t,x,ν)) θ = angularD (fun ν => B.u (0,z,ν)) θ :=
    (congrArg WithLp.snd hΨ).symm
  have hH := h.hessian_ray ht θ y
  rw [hX,← hz] at hH
  have hH' : ‖roundH (fun ν => B.u (t,x,ν)) θ‖ ≤ ‖roundH (fun ν => B.u (0,z,ν)) θ‖ + A^2 := by
    have h1 : A^2 * t ≤ A^2 := mul_le_of_le_one_right (sq_nonneg _) (ht.2.trans B.S_le)
    linarith [norm_sub_norm_le (roundH (fun ν => B.u (t,x,ν)) θ) (roundH (fun ν => B.u (0,z,ν)) θ)]
  have hl : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν : Sphere => ⟪z,(ν:Space)⟫) θ :=
    (innerSL ℝ z).contDiff.contMDiff.contMDiffAt.comp θ (PhaseSlab.position_smooth θ)
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => B.u (0,z,ν)) θ :=
    PhaseSlab.phase_smooth B.phase (p := (0,z)) h0 (mem_univ θ)
  obtain ⟨h1,h2⟩ := PhaseSlab.angular_add hl (hs.sub hl)
  obtain ⟨j1,j2,j3⟩ := PhaseSlab.linear_jets z θ
  have hj := ha.jets z θ
  have he : (fun ν : Sphere => ⟪z,(ν:Space)⟫ + (B.u (0,z,ν) - ⟪z,(ν:Space)⟫)) =
      fun ν => B.u (0,z,ν) := funext fun ν => add_sub_cancel _ _
  change angularD (fun ν : Sphere => ⟪z,(ν:Space)⟫ + (B.u (0,z,ν) - ⟪z,(ν:Space)⟫)) θ = _ at h1
  change roundH (fun ν : Sphere => ⟪z,(ν:Space)⟫ + (B.u (0,z,ν) - ⟪z,(ν:Space)⟫)) θ = _ at h2
  rw [he] at h1 h2
  have k1 : |B.u (0,z,θ)| ≤ ‖z‖ + |B.u (0,z,θ) - ⟪z,(θ:Space)⟫| := by
    have := abs_sub_abs_le_abs_sub (B.u (0,z,θ)) ⟪z,(θ:Space)⟫
    linarith
  have k2 := (h1 ▸ norm_add_le _ _ : ‖angularD (fun ν => B.u (0,z,ν)) θ‖ ≤ _)
  have k3 := (h2 ▸ norm_add_le _ _ : ‖roundH (fun ν => B.u (0,z,ν)) θ‖ ≤ _)
  rw [hu,hd,phaseConst]
  change _ + ‖angularD (fun ν : Sphere => B.u (0,z,ν) - ⟪z,(ν:Space)⟫) θ‖ + _ ≤ _ at hj
  change _ ≤ _ + ‖angularD (fun ν : Sphere => B.u (0,z,ν) - ⟪z,(ν:Space)⟫) θ‖ at k2
  change _ ≤ _ + ‖roundH (fun ν : Sphere => B.u (0,z,ν) - ⟪z,(ν:Space)⟫) θ‖ at k3
  nlinarith [sq_nonneg A]

theorem radii (hr : 0 < r) : 1 ≤ innerRadius A Λ r ∧ r + 2 ≤ innerRadius A Λ r := by
  have ha := h.scale_one_le
  have h1 : r ≤ A*√Λ*r := le_mul_of_one_le_left hr.le ha
  have h2 : A*√Λ*r + 1 ≤ A*√Λ*(A*√Λ*r + 1) := le_mul_of_one_le_left (by linarith) ha
  constructor <;> rw [innerRadius] <;> linarith

theorem phaseConst_pos (hI : 0 ≤ I₀) (hr : 0 < r) : 1 ≤ phaseConst A Λ I₀ r := by
  have h1 := (h.radii hr).1
  have h2 := Real.sqrt_nonneg Λ
  rw [phaseConst,outerRadius]
  nlinarith [sq_nonneg A]

theorem angleConst_pos (hI : 0 ≤ I₀) (hr : 0 < r) : 0 < angleConst A Λ I₀ r := by
  have hA : 0 < A := zero_lt_one.trans_le h.one_le
  have hB := zero_lt_one.trans_le (h.phaseConst_pos hI hr)
  have ha := zero_lt_one.trans_le h.scale_one_le
  have hp := Real.pi_pos
  exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))

/-- The closed neighbourhood of `B_r` of radius `πAB|ω-ν|` for the slice distance, defined with
the infimum of the distances to the points of `B_r`, lies in `B_{r+1/2}`. -/
theorem enlargement (hI : 0 ≤ I₀) (hr : 0 < r) (ht : t ∈ Icc 0 S) {α ν : Sphere}
    (hd : ‖(α:Space) - ν‖ ≤ angleConst A Λ I₀ r) {x : Space}
    (hx : ⨅ x' : Metric.closedBall (0:Space) r, (B.riemannian ht).dist x x' ≤
      Real.pi*A*phaseConst A Λ I₀ r*‖(α:Space) - ν‖) : ‖x‖ ≤ r + 1/2 := by
  have hs : 0 < √Λ := Real.sqrt_pos.mpr B.Λ_pos
  have hB := zero_lt_one.trans_le (h.phaseConst_pos hI hr)
  have ha := zero_lt_one.trans_le h.scale_one_le
  have : Nonempty (Metric.closedBall (0:Space) r) := ⟨⟨0,Metric.mem_closedBall_self hr.le⟩⟩
  have h1 : (√Λ)⁻¹ * (‖x‖ - r) ≤ ⨅ x' : Metric.closedBall (0:Space) r,
      (B.riemannian ht).dist x x' := by
    refine le_ciInf fun x' => le_trans ?_ (B.dist_comparison ht x x').1
    have h2 : ‖(x':Space)‖ ≤ r := mem_closedBall_zero_iff.mp x'.2
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le x x']) (inv_pos.mpr hs).le
  have h2 := (inv_mul_le_iff₀ hs).mp (h1.trans hx)
  have hp : 0 < 2*Real.pi*(A*√Λ)*phaseConst A Λ I₀ r := by
    have := Real.pi_pos
    positivity
  have h3 : ‖(α:Space) - ν‖ ≤ (2*Real.pi*(A*√Λ)*phaseConst A Λ I₀ r)⁻¹ :=
    hd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h4 := mul_le_mul_of_nonneg_left h3 hp.le
  rw [mul_inv_cancel₀ hp.ne'] at h4
  linarith

/-- For `|ω-ν| ≤ min{1/4,(64A⁹)⁻¹,(2πaB)⁻¹}` the closed neighbourhood of `B_r` of radius
`πAB|ω-ν|` for the slice distance lies in `B_{r₁}`. -/
theorem enlargement_subset (hI : 0 ≤ I₀) (hr : 0 < r) (ht : t ∈ Icc 0 S) {α ν : Sphere}
    (hd : ‖(α:Space) - ν‖ ≤ angleConst A Λ I₀ r) :
    {x | ⨅ x' : Metric.closedBall (0:Space) r, (B.riemannian ht).dist x x' ≤
      Real.pi*A*phaseConst A Λ I₀ r*‖(α:Space) - ν‖} ⊆
        Metric.closedBall (0:Space) (innerRadius A Λ r) := fun x hx =>
  mem_closedBall_zero_iff.mpr ((h.enlargement hI hr ht hd hx).trans (by
    linarith [(h.radii hr).2]))

end Charts
end Buffer.BufferSlab
end Curvature.Optical
