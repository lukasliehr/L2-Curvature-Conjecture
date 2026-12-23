import Curvature.Geometry.TensorEvaluation
import Curvature.Optical.Buffer.LabelDensity
import Curvature.Optical.ParameterInverse
import Curvature.Optical.PhaseSlab.AngularObjects

/-!
# Planar labels on a nearby level

Lemma `st:geometry-scope:graph`. For `|ϑ-ω| ≤ (64A⁹)⁻¹` the function `s ↦ u_ω(Ψ_ϑ⁻¹(s,y))` has
derivative at least `(2A²)⁻¹`, so it is a bijection of ℝ with smooth inverse in `(v,y)`. This gives
global coordinates `(u_ω,y_ϑ)` of the slice. On a tangent vector of a level of `u_ω` the component
`du_ϑ` is small, and the Gram determinant gives the area bounds.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology RealInnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open NormalData (Ψ)
open NormalizedPhase (AngularBasis join label labelIso label_fst label_norm)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "std" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A family of functions of one variable with derivative bounded below by a positive constant has
a global inverse which is smooth in the parameter and the value. -/
theorem global_inverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {F : P × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {c : ℝ} (hc : 0 < c)
    (hd : ∀ q, c ≤ fderiv ℝ F q (0,1)) : ∃ σ : P × ℝ → ℝ, ContDiff ℝ ∞ σ ∧
      (∀ y s, σ (y,F (y,s)) = s) ∧ ∀ y v, F (y,σ (y,v)) = v := by
  have h1 (y : P) (s : ℝ) : HasDerivAt (fun s => F (y,s)) (fderiv ℝ F (y,s) (0,1)) s :=
    HasFDerivAt.comp_hasDerivAt (l := F) s ((hF.differentiable (by simp)) (y,s)).hasFDerivAt
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
  have hf (y : P) : Differentiable ℝ fun s => F (y,s) := fun s => (h1 y s).differentiableAt
  have h2 (y : P) (s : ℝ) : c ≤ deriv (fun s => F (y,s)) s := (h1 y s).deriv ▸ hd (y,s)
  have hm (y : P) : StrictMono fun s => F (y,s) :=
    strictMono_of_deriv_pos fun s => hc.trans_le (h2 y s)
  have hs (y : P) : Function.Surjective fun s => F (y,s) := by
    refine (hf y).continuous.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop (f₁ := fun s => c * (s - 0) + F (y,0)) ?_
        (tendsto_atTop_add_const_right _ _ ((tendsto_id.const_mul_atTop hc).congr fun s => by
          rw [sub_zero]; rfl))
      filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
      linarith [mul_sub_le_image_sub_of_le_deriv (hf y) (h2 y) hs]
    · refine tendsto_atBot_mono' atBot (f₁ := fun s => F (y,0) - c * (0 - s)) ?_ ?_
      · filter_upwards [eventually_le_atBot (0:ℝ)] with s hs
        linarith [mul_sub_le_image_sub_of_le_deriv (hf y) (h2 y) hs]
      · refine (tendsto_atBot_add_const_left _ (F (y,0))
          (tendsto_id.const_mul_atBot hc)).congr fun s => ?_
        change F (y,0) + c * s = _
        ring
  choose σ hσ using hs
  have hl (y : P) (s : ℝ) : σ y (F (y,s)) = s := (hm y).injective (hσ y (F (y,s)))
  refine ⟨fun q => σ q.1 q.2,contDiff_iff_contDiffAt.mpr fun q => ?_,hl,hσ⟩
  obtain ⟨y,v⟩ := q
  have hi : (fderiv ℝ (fun s => F (y,s)) (σ y v)).IsInvertible := by
    have h0 : fderiv ℝ F (y,σ y v) (0,1) ≠ 0 := (hc.trans_le (hd _)).ne'
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h0),?_⟩
    rw [(h1 y (σ y v)).hasFDerivAt.fderiv]
    ext
    change (1:ℝ) * fderiv ℝ F (y,σ y v) (0,1) = (1:ℝ) • _
    rw [smul_eq_mul]
  obtain ⟨U,V,H,-,-,-,hV,hq,hH,-,hr⟩ :=
    parameter_inverse isOpen_univ (mem_univ (y,σ y v)) hF.contDiffOn hi
  have hq' : (y,v) ∈ V := by
    have h := hq
    rwa [show F (y,σ y v) = v from hσ y v] at h
  refine (hH.contDiffAt (hV.mem_nhds hq')).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hq'] with z hz
  exact (hm z.1).injective ((hσ z.1 z.2).trans (hr z hz).2.symm)

namespace BufferSlab

variable {S Λ A : ℝ} (B : BufferSlab S Λ) {θ : Sphere} (a : AngularBasis θ)

/-- The two components `y_ϑ` of `d_ϑu` in a round orthonormal basis. -/
def planar (p : ℝ × Space) : R₂ := ((label a).symm (Ψ B.u p.1 θ p.2)).2

theorem planar_apply (p : ℝ × Space) (i : Fin 2) :
    B.planar a p i = angularD (fun ν => B.u (p.1,p.2,ν)) θ (a i) :=
  NormalizedPhase.labelIso_succ a (Ψ B.u p.1 θ p.2) i

theorem labels_eq (p : ℝ × Space) :
    (label a).symm (Ψ B.u p.1 θ p.2) = (B.u (p.1,p.2,θ),B.planar a p) := by
  refine Prod.ext ?_ rfl
  rw [← label_fst a,(label a).apply_symm_apply]
  rfl

/-- The normals of two angles differ by at most `A|ϑ-ω|`, so the differentials of the two phases
are close after multiplication with the lapses. -/
theorem normal_difference (h : B.Charts A) {t : ℝ} (ht : t ∈ Icc 0 S) (θ ν : Sphere)
    (x Z : Space) : |B.b (t,x) ν * fderiv ℝ (fun x => B.u (t,x,ν)) x Z -
      B.b (t,x) θ * fderiv ℝ (fun x => B.u (t,x,θ)) x Z| ≤
        A * ‖(θ:Space) - ν‖ * B.slab.length (t,x) Z := by
  have hn (ν : Sphere) : B.slab.slice (t,x) (B.N (t,x) ν) Z =
      -(B.b (t,x) ν * fderiv ℝ (fun x => B.u (t,x,ν)) x Z) := by
    refine (PhaseSlab.normal_pair B.phase (p := (t,x)) ht Z).trans ?_
    rw [PhaseSlab.dx,mvfderiv,mfderiv_eq_fderiv]
    rfl
  have h1 : |B.slab.slice (t,x) (B.N (t,x) θ - B.N (t,x) ν) Z| ≤
      B.slab.length (t,x) (B.N (t,x) θ - B.N (t,x) ν) * B.slab.length (t,x) Z :=
    (B.slab.riemannian t ht).abs_inner_le x _ _
  rw [map_sub,sub_apply,hn,hn] at h1
  have h2 := mul_le_mul_of_nonneg_right (h.chord t ht x θ ν) (length_nonneg B.slab (t,x) Z)
  refine le_trans (le_of_eq (congrArg abs ?_)) (h1.trans h2)
  ring

end BufferSlab

namespace BufferSlab.Charts

variable {S Λ A : ℝ} {B : BufferSlab S Λ} (h : B.Charts A) {t : ℝ} (ht : t ∈ Icc 0 S)
    {θ : Sphere} (a : AngularBasis θ)
include h ht

theorem planar_chart (z : ℝ × R₂) : B.planar a (t,B.chart a (t,z)) = z.2 := by
  have h1 : Ψ B.u t θ (B.chart a (t,z)) = label a z := h.right θ ht (label a z)
  rw [BufferSlab.planar]
  change ((label a).symm (Ψ B.u t θ (B.chart a (t,z)))).2 = _
  rw [h1,(label a).symm_apply_apply]

theorem chart_planar (x : Space) : B.chart a (t,(B.u (t,x,θ),B.planar a (t,x))) = x := by
  have h1 := B.labels_eq a (t,x)
  change B.X θ (t,label a (B.u (t,x,θ),B.planar a (t,x))) = x
  rw [← h1,(label a).apply_symm_apply]
  exact h.left θ ht x

theorem labels_smooth : ContDiff ℝ ∞ fun x => (label a).symm (Ψ B.u t θ x) := by
  obtain ⟨e,-,he⟩ := NormalizedPhase.cut_slice a (h.slices θ) ht
  rw [show (fun x => (label a).symm (Ψ B.u t θ x)) = e.symm from funext fun x => (he x).symm]
  exact e.symm.contMDiff.contDiff

theorem planar_smooth : ContDiff ℝ ∞ fun x => B.planar a (t,x) := (h.labels_smooth ht a).snd

theorem phase_smooth (ν : Sphere) : ContDiff ℝ ∞ fun x => B.u (t,x,ν) := by
  have he : (fun x => B.u (t,x,ν)) = fun x =>
      ((label (PhaseSlab.planeBasis ν)).symm (Ψ B.u t ν x)).1 := funext fun x =>
    (congrArg Prod.fst (B.labels_eq (PhaseSlab.planeBasis ν) (t,x))).symm
  rw [he]
  exact (h.labels_smooth ht (PhaseSlab.planeBasis ν)).fst

/-- The two differential bounds in the components `(du_ϑ,dy_ϑ)`. -/
theorem split_bounds (x Z : Space) :
    B.slab.length (t,x) Z^2 ≤ A^2 * (fderiv ℝ (fun x => B.u (t,x,θ)) x Z^2 +
      ‖fderiv ℝ (fun x => B.planar a (t,x)) x Z‖^2) ∧
    fderiv ℝ (fun x => B.u (t,x,θ)) x Z^2 + ‖fderiv ℝ (fun x => B.planar a (t,x)) x Z‖^2 ≤
      A^2 * B.slab.length (t,x) Z^2 := by
  have h1 : HasFDerivAt (fun x => (B.u (t,x,θ),B.planar a (t,x)))
      ((fderiv ℝ (fun x => B.u (t,x,θ)) x).prod (fderiv ℝ (fun x => B.planar a (t,x)) x)) x :=
    (((h.phase_smooth ht θ).differentiable (by simp)) x).hasFDerivAt.prodMk
      (((h.planar_smooth ht a).differentiable (by simp)) x).hasFDerivAt
  have hx := h.chart_planar ht a x
  have h2 : spatialDeriv (B.chart a) (t,(B.u (t,x,θ),B.planar a (t,x)))
      (fderiv ℝ (fun x => B.u (t,x,θ)) x Z,fderiv ℝ (fun x => B.planar a (t,x)) x Z) = Z := by
    have hc := (((h.chart_smooth a).spatial ht).differentiable (by simp)
      (B.u (t,x,θ),B.planar a (t,x))).hasFDerivAt.comp x h1
    have he : ((fun z => B.chart a (t,z)) ∘ fun x => (B.u (t,x,θ),B.planar a (t,x))) = id :=
      funext fun x => h.chart_planar ht a x
    rw [he] at hc
    exact DFunLike.congr_fun (hc.unique (hasFDerivAt_id x)) Z
  have h3 : fderiv ℝ (Ψ B.u t θ) x Z =
      label a (fderiv ℝ (fun x => B.u (t,x,θ)) x Z,fderiv ℝ (fun x => B.planar a (t,x)) x Z) := by
    have h5 := h.label_deriv a ht (B.u (t,x,θ),B.planar a (t,x))
      (fderiv ℝ (fun x => B.u (t,x,θ)) x Z,fderiv ℝ (fun x => B.planar a (t,x)) x Z)
    rwa [h2,hx] at h5
  have h4 : ‖fderiv ℝ (Ψ B.u t θ) x Z‖^2 = fderiv ℝ (fun x => B.u (t,x,θ)) x Z^2 +
      ‖fderiv ℝ (fun x => B.planar a (t,x)) x Z‖^2 := by rw [h3,label_norm]
  rw [← h4,← mul_pow,← mul_pow]
  exact ⟨pow_le_pow_left₀ (length_nonneg _ _ _) (h.inverse t ht θ x Z) 2,
    pow_le_pow_left₀ (norm_nonneg (fderiv ℝ (Ψ B.u t θ) x Z)) (h.forward t ht θ x Z) 2⟩

variable {ν : Sphere} (hd : ‖(θ:Space) - ν‖ ≤ (64*A^9)⁻¹)
include hd

omit ht in
theorem small_angle : A^2 * ‖(θ:Space) - ν‖ ≤ (2*A)⁻¹ := by
  have hA := h.one_le
  have h0 : 0 < A := zero_lt_one.trans_le hA
  have h1 : A^2 * (64*A^9)⁻¹ ≤ (2*A)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    calc A^2 * (2*A) = 2 * A^3 := by ring
      _ ≤ 64 * A^9 := mul_le_mul (by norm_num) (pow_le_pow_right₀ hA (by norm_num))
          (by positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg A)).trans h1

/-- The derivative of `u_ω` in the first optical coordinate of the angle ϑ. -/
theorem level_derivative (z : ℝ × R₂) : (2*A^2)⁻¹ ≤
    fderiv ℝ (fun z => B.u (t,B.chart a (t,z),ν)) z (1,0) := by
  have hA := h.one_le
  have h0 : 0 < A := zero_lt_one.trans_le hA
  have hc := ((h.chart_smooth a).spatial ht).differentiable (by simp) z
  have hu (ν : Sphere) := ((h.phase_smooth ht ν).differentiable (by simp)) (B.chart a (t,z))
  have he (ν : Sphere) : fderiv ℝ (fun z => B.u (t,B.chart a (t,z),ν)) z (1,0) =
      fderiv ℝ (fun x => B.u (t,x,ν)) (B.chart a (t,z)) (spatialDeriv (B.chart a) (t,z) (1,0)) :=
    DFunLike.congr_fun (HasFDerivAt.comp (g := fun x => B.u (t,x,ν)) z (hu ν).hasFDerivAt
      hc.hasFDerivAt).fderiv (1,0)
  have h1 : fderiv ℝ (fun x => B.u (t,x,θ)) (B.chart a (t,z))
      (spatialDeriv (B.chart a) (t,z) (1,0)) = 1 := by
    rw [← he θ]
    have h2 : (fun z => B.u (t,B.chart a (t,z),θ)) = Prod.fst := funext fun z => h.u_chart a ht z
    rw [h2,fderiv_fst]
    rfl
  have h2 : B.slab.length (t,B.chart a (t,z)) (spatialDeriv (B.chart a) (t,z) (1,0)) ≤ A := by
    have h3 := h.inverse t ht θ (B.chart a (t,z)) (spatialDeriv (B.chart a) (t,z) (1,0))
    have h4 : ‖label a ((1:ℝ),(0:R₂))‖ = 1 := by
      have h5 := label_norm a ((1:ℝ),(0:R₂))
      rw [norm_zero,zero_pow two_ne_zero,add_zero] at h5
      exact (pow_left_inj₀ (norm_nonneg (label a ((1:ℝ),(0:R₂)))) zero_le_one two_ne_zero).mp h5
    rwa [h.label_deriv a ht,h4,mul_one] at h3
  have h3 := B.normal_difference h ht θ ν (B.chart a (t,z))
    (spatialDeriv (B.chart a) (t,z) (1,0))
  rw [h1,mul_one] at h3
  have h4 : A * ‖(θ:Space) - ν‖ * B.slab.length (t,B.chart a (t,z))
      (spatialDeriv (B.chart a) (t,z) (1,0)) ≤ (2*A)⁻¹ :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_trans (le_of_eq (by ring))
      (h.small_angle hd))
  have h5 := (h.b_mem t ht (B.chart a (t,z)) θ).1
  obtain ⟨h6,h7⟩ := h.b_mem t ht (B.chart a (t,z)) ν
  have h8 : 0 < B.b (t,B.chart a (t,z)) ν := (inv_pos.mpr h0).trans_le h6
  have h9 := (abs_le.mp (h3.trans h4)).1
  rw [he]
  set d := fderiv ℝ (fun x => B.u (t,x,ν)) (B.chart a (t,z))
    (spatialDeriv (B.chart a) (t,z) (1,0))
  have h10 : (2*A)⁻¹ ≤ B.b (t,B.chart a (t,z)) ν * d := by
    have : A⁻¹ = (2*A)⁻¹ + (2*A)⁻¹ := by field_simp; norm_num
    linarith
  have h11 : 0 < d := (mul_pos_iff_of_pos_left h8).mp ((inv_pos.mpr (by positivity)).trans_le h10)
  have h12 : (2*A)⁻¹ ≤ A * d := h10.trans (mul_le_mul_of_nonneg_right h7 h11.le)
  rw [inv_le_iff_one_le_mul₀ (by positivity)] at h12 ⊢
  linarith

/-- On a vector tangent to a level of `u_ω` the planar component controls the length. -/
theorem tangent_bounds (x : Space) {Z : Space} (hZ : fderiv ℝ (fun x => B.u (t,x,ν)) x Z = 0) :
    (A^2)⁻¹ * ‖fderiv ℝ (fun x => B.planar a (t,x)) x Z‖^2 ≤ B.slab.length (t,x) Z^2 ∧
      B.slab.length (t,x) Z^2 ≤ 2*A^2 * ‖fderiv ℝ (fun x => B.planar a (t,x)) x Z‖^2 := by
  have hA := h.one_le
  have h0 : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨h1,h2⟩ := h.split_bounds ht a x Z
  have hl := length_nonneg B.slab (t,x) Z
  have h3 := B.normal_difference h ht θ ν x Z
  rw [hZ,mul_zero,zero_sub,abs_neg,abs_mul] at h3
  have h5 := (h.b_mem t ht x θ).1
  rw [abs_of_pos ((inv_pos.mpr h0).trans_le h5)] at h3
  set d := fderiv ℝ (fun x => B.u (t,x,θ)) x Z
  set l := B.slab.length (t,x) Z
  have h6 : A⁻¹ * |d| ≤ A * ‖(θ:Space) - ν‖ * l :=
    (mul_le_mul_of_nonneg_right h5 (abs_nonneg d)).trans h3
  have h7 : |d| ≤ (2*A)⁻¹ * l := by
    have h8 := (inv_mul_le_iff₀ h0).mp h6
    refine h8.trans (le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (h.small_angle hd) hl))
  have h9 : A^2 * d^2 ≤ (1/2) * l^2 := by
    have h10 := pow_le_pow_left₀ (abs_nonneg d) h7 2
    rw [sq_abs,mul_pow] at h10
    have h11 := mul_le_mul_of_nonneg_left h10 (sq_nonneg A)
    have h12 : A^2 * ((2*A)⁻¹^2 * l^2) = (1/4) * l^2 := by field_simp; ring
    rw [h12] at h11
    linarith [sq_nonneg l]
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    linarith [sq_nonneg d]
  · linarith

/-- `st:geometry-scope:graph`. The components `y_ϑ` of `d_ϑu` are global coordinates on every level
of `u_ω`, jointly smooth with the value `v` of the level. In these coordinates the area of
`P_{t,v,ω}` has a density between `A⁻²` and `2A²`. -/
theorem graph_chart : ∃ e : (ℝ × R₂) ≃ₘ[ℝ] Space,
    (∀ z, B.u (t,e z,ν) = z.1 ∧ B.planar a (t,e z) = z.2) ∧
    (∀ x, e.symm x = (B.u (t,x,ν),B.planar a (t,x))) ∧
    ∀ v, ∃ J : R₂ → ℝ, Continuous J ∧ (∀ y, (A^2)⁻¹ ≤ J y ∧ J y ≤ 2*A^2) ∧
      PhaseSlab.sectionArea B.phase t v ν =
        (volume.withDensity fun y => ENNReal.ofReal (J y)).map fun y => e (v,y) := by
  have hA := h.one_le
  have h0 : 0 < A := zero_lt_one.trans_le hA
  let F : R₂ × ℝ → ℝ := fun q => B.u (t,B.chart a (t,(q.2,q.1)),ν)
  have hc := (h.chart_smooth a).spatial ht
  have hF₀ : ContDiff ℝ ∞ fun z : ℝ × R₂ => B.u (t,B.chart a (t,z),ν) :=
    (h.phase_smooth ht ν).comp hc
  have hF : ContDiff ℝ ∞ F := hF₀.comp (contDiff_snd.prodMk contDiff_fst)
  have hF' (q : R₂ × ℝ) : (2*A^2)⁻¹ ≤ fderiv ℝ F q (0,1) := by
    have h1 : HasFDerivAt F ((fderiv ℝ (fun z : ℝ × R₂ => B.u (t,B.chart a (t,z),ν))
        (q.2,q.1)).comp ((ContinuousLinearMap.snd ℝ R₂ ℝ).prod (.fst ℝ R₂ ℝ))) q :=
      HasFDerivAt.comp (g := fun z : ℝ × R₂ => B.u (t,B.chart a (t,z),ν)) q
        ((hF₀.differentiable (by simp)) _).hasFDerivAt (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
    rw [h1.fderiv]
    exact h.level_derivative ht a hd (q.2,q.1)
  obtain ⟨σ,hσ,hl,hr⟩ := global_inverse hF (c := (2*A^2)⁻¹) (by positivity) hF'
  let e : (ℝ × R₂) ≃ₘ[ℝ] Space :=
    { toFun := fun z => B.chart a (t,(σ (z.2,z.1),z.2))
      invFun := fun x => (B.u (t,x,ν),B.planar a (t,x))
      left_inv := fun z => Prod.ext (hr z.2 z.1) (h.planar_chart ht a _)
      right_inv := fun x => by
        have h1 := hl (B.planar a (t,x)) (B.u (t,x,θ))
        have h2 : F (B.planar a (t,x),B.u (t,x,θ)) = B.u (t,x,ν) := by
          change B.u (t,B.chart a (t,(B.u (t,x,θ),B.planar a (t,x))),ν) = _
          rw [h.chart_planar ht a x]
        change B.chart a (t,(σ (B.planar a (t,x),B.u (t,x,ν)),B.planar a (t,x))) = x
        rw [← h2,h1]
        exact h.chart_planar ht a x
      contMDiff_toFun := (hc.comp ((hσ.comp (contDiff_snd.prodMk contDiff_fst)).prodMk
        contDiff_snd)).contMDiff
      contMDiff_invFun := ((h.phase_smooth ht ν).prodMk (h.planar_smooth ht a)).contMDiff }
  have hu (z : ℝ × R₂) : B.u (t,e z,ν) = z.1 := hr z.2 z.1
  have hy (z : ℝ × R₂) : B.planar a (t,e z) = z.2 := h.planar_chart ht a _
  refine ⟨e,fun z => ⟨hu z,hy z⟩,fun x => rfl,fun v => ?_⟩
  let Y : R₂ → Space := fun y => e (v,y)
  have hY : ContDiff ℝ ∞ Y := e.contMDiff.contDiff.comp (contDiff_const.prodMk contDiff_id)
  let M : R₂ → Matrix (Fin 2) (Fin 2) ℝ := fun y => gram (B.slab.slice (t,Y y)) (fderiv ℝ Y y)
  have hM : Continuous fun y => (M y).det := by
    have h1 : Continuous fun y => B.slab.slice (t,Y y) :=
      ((B.slice_smooth.spatial ht).continuous).comp hY.continuous
    have h2 : Continuous (fderiv ℝ Y) := hY.continuous_fderiv (by simp)
    refine Continuous.matrix_det (continuous_matrix fun i k => ?_)
    exact (h1.clm_apply (h2.clm_apply continuous_const)).clm_apply (h2.clm_apply continuous_const)
  have hq (y w : R₂) : (A^2)⁻¹ * ‖w‖^2 ≤ w.ofLp ⬝ᵥ M y *ᵥ w.ofLp ∧
      w.ofLp ⬝ᵥ M y *ᵥ w.ofLp ≤ 2*A^2 * ‖w‖^2 := by
    have h1 : fderiv ℝ (fun x => B.u (t,x,ν)) (Y y) (fderiv ℝ Y y w) = 0 := by
      have h2 := ((h.phase_smooth ht ν).differentiable (by simp) (Y y)).hasFDerivAt.comp y
        (hY.differentiable (by simp) y).hasFDerivAt
      have h3 : (fun x => B.u (t,x,ν)) ∘ Y = fun _ => v := funext fun y => hu (v,y)
      rw [h3] at h2
      exact DFunLike.congr_fun (h2.unique (hasFDerivAt_const v y)) w
    have h2 : fderiv ℝ (fun x => B.planar a (t,x)) (Y y) (fderiv ℝ Y y w) = w := by
      have h2 := ((h.planar_smooth ht a).differentiable (by simp) (Y y)).hasFDerivAt.comp y
        (hY.differentiable (by simp) y).hasFDerivAt
      have h3 : (fun x => B.planar a (t,x)) ∘ Y = id := funext fun y => hy (v,y)
      rw [h3] at h2
      exact DFunLike.congr_fun (h2.unique (hasFDerivAt_id y)) w
    have h3 := h.tangent_bounds ht a hd (Y y) h1
    rw [h2] at h3
    rw [gram_quadratic,← B.length_sq (p := (t,Y y)) ht]
    exact h3
  have hs (y : R₂) : (M y).IsSymm := .ext fun i k => B.slice_symm ht (Y y) _ _
  have hle : (A^2)⁻¹ ≤ 2*A^2 := by
    have : 1 ≤ A^2 := one_le_pow₀ hA
    exact (inv_le_one_of_one_le₀ this).trans (by linarith)
  refine ⟨fun y => √(M y).det,hM.sqrt,fun y => ?_,?_⟩
  · obtain ⟨-,⟨h1,h2⟩,-⟩ := positive_matrix_bounds (hs y) (by positivity) hle (hq y)
    exact ⟨Real.le_sqrt_of_sq_le h1,(Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity))⟩
  · rw [PhaseSlab.sectionArea_eq B.phase ht (mem_univ ν),
      level_area (PhaseSlab.regular B.phase ht (mem_univ ν)) e hu v]
    refine congrArg (fun J => (volume.withDensity J).map Y) (funext fun y => ?_)
    refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => ENNReal.ofReal √M.det) ?_
    ext i k
    rw [areaMatrix_apply]
    rfl

/-- The two area bounds for integrals of nonnegative Borel functions over a level of `u_ω`. -/
theorem graph_lintegral (v : ℝ) : ∃ Y : R₂ → Space, ContDiff ℝ ∞ Y ∧
    (∀ y, B.u (t,Y y,ν) = v ∧ B.planar a (t,Y y) = y) ∧
    (∀ x, B.u (t,x,ν) = v → Y (B.planar a (t,x)) = x) ∧
    ∀ f : Space → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (A^2)⁻¹ * ∫⁻ y, f (Y y) ≤ ∫⁻ x, f x ∂PhaseSlab.sectionArea B.phase t v ν ∧
      ∫⁻ x, f x ∂PhaseSlab.sectionArea B.phase t v ν ≤ ENNReal.ofReal (2*A^2) * ∫⁻ y, f (Y y) := by
  obtain ⟨e,he,hi,hJ⟩ := h.graph_chart ht a hd
  obtain ⟨J,hJc,hJb,hm⟩ := hJ v
  have hY : ContDiff ℝ ∞ fun y => e (v,y) :=
    e.contMDiff.contDiff.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun y => e (v,y),hY,fun y => he (v,y),fun x hx => ?_,fun f hf => ?_⟩
  · have h1 := e.apply_symm_apply x
    rwa [hi x,hx] at h1
  have hfm : Measurable fun y => f (e (v,y)) := hf.comp hY.continuous.measurable
  have hJm : Measurable fun y => ENNReal.ofReal (J y) := hJc.measurable.ennreal_ofReal
  rw [hm,lintegral_map hf hY.continuous.measurable,
    lintegral_withDensity_eq_lintegral_mul _ hJm hfm,← lintegral_const_mul _ hfm,
    ← lintegral_const_mul _ hfm]
  exact ⟨lintegral_mono fun y => mul_le_mul' (ENNReal.ofReal_le_ofReal (hJb y).1) le_rfl,
    lintegral_mono fun y => mul_le_mul' (ENNReal.ofReal_le_ofReal (hJb y).2) le_rfl⟩

end BufferSlab.Charts
end Curvature.Optical.Buffer
