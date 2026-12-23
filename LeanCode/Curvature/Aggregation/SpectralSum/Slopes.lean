import Curvature.Aggregation.SpectralSum.DensityGradient
import Curvature.Optical.Buffer.Angular.NormalGradient
import Curvature.Optical.Buffer.Angular.SymbolArrays

/-!
# Amplitudes and their slopes on the faces

For Lemma `st:fd147-1:tensor-annuli`, step 2. An amplitude has size `M` when it is smooth through
both caps, bounded by `M`, and its derivatives along the frame are bounded by `M` in the own norm.
Products of such amplitudes are again of this kind. The components `g_t(N,E_k)`, the lapse, its
inverse, the density and the weights `f_m` are examples, by the bounds for `∇b`, `∇N`, the
connection of the frame and `∇ρ`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.AngularGeometry (two)
open Optical.AngularGeometry.NormalSlab (SmoothVector diff)
open Optical.Buffer (SliceFrame)
open Optical.PhaseSlab (covE size)
open SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {x : ℝ × Space} {z w : ℝ × Space → Sphere → ℝ} {M N : ℝ}

/-! ### Derivatives of products -/

/-- `∂_vg_t(Y,Z) = g_t(∇_vY,Z) + g_t(Y,∇_vZ)`. -/
theorem pair_slope (hx : x.1 ∈ Icc 0 S) {Y Z : ℝ × Space → Space}
    (hY : ContDiffOn ℝ ∞ Y (closedSlab S)) (hZ : ContDiffOn ℝ ∞ Z (closedSlab S)) (v : Space) :
    spaceD (fun q => X.datum.slab.slice q (Y q) (Z q)) x v =
      X.datum.slab.slice x (covE X.datum.slab x Y ((0:ℝ),v)) (Z x) +
        X.datum.slab.slice x (Y x) (covE X.datum.slab x Z ((0:ℝ),v)) := by
  have hY' := X.spatial_field hY
  have hZ' := X.spatial_field hZ
  have e : (fun q => X.datum.slab.slice q (Y q) (Z q)) =
      fun q => X.datum.slab.metric q ((0:ℝ),Y q) ((0:ℝ),Z q) := funext fun q => by
    rw [Optical.PhaseSlab.metric_slice,mul_zero,zero_add]
  have hs : Optical.AngularGeometry.NormalSlab.SmoothFunction X.time Space
      (fun q => X.datum.slab.slice q (Y q) (Z q)) := by
    rw [e]
    exact Optical.Buffer.function_of_contDiff
      (((Optical.Buffer.metric_contDiff X.datum.slab).clm_apply
        (Optical.Buffer.vector_contDiff hY')).clm_apply (Optical.Buffer.vector_contDiff hZ'))
  have h1 : spaceD (fun q => X.datum.slab.slice q (Y q) (Z q)) x v =
      diff X.time (fun q => X.datum.slab.slice q (Y q) (Z q)) x ((0:ℝ),v) :=
    (congrArg (fun L : Space →L[ℝ] ℝ => L v) mfderiv_eq_fderiv).symm.trans
      (Optical.PhaseSlab.diff_slice hs hx X.datum.slab v).symm
  rw [h1,e]
  refine (X.datum.slab.metric_rule hY' hZ' hx ((0:ℝ),v)).trans ?_
  rw [Optical.PhaseSlab.metric_slice,Optical.PhaseSlab.metric_slice,Optical.Buffer.covE_snd hx,
    Optical.Buffer.covE_snd hx,mul_zero,mul_zero,zero_mul,zero_add,zero_add]

omit X in
theorem slope_mul (hz : SmoothAmp S z) (hw : SmoothAmp S w) (hx : x.1 ∈ Icc 0 S) (θ : Sphere)
    (v : Space) : spaceD (fun y => z y θ * w y θ) x v =
      z x θ * spaceD (fun y => w y θ) x v + w x θ * spaceD (fun y => z y θ) x v := by
  have h := ((hz.hasFDerivAt hx θ).mul (hw.hasFDerivAt hx θ)).fderiv
  exact congrArg (fun L : Space →L[ℝ] ℝ => L v) h

omit X in
theorem slope_neg (z : ℝ × Space → Sphere → ℝ) (x : ℝ × Space) (θ : Sphere) (v : Space) :
    spaceD (fun y => -z y θ) x v = -spaceD (fun y => z y θ) x v := by
  rw [spaceD,fderiv_fun_neg]
  rfl

omit X in
theorem slope_inv (hz : SmoothAmp S z) (hx : x.1 ∈ Icc 0 S) (θ : Sphere) (h0 : z x θ ≠ 0)
    (v : Space) : spaceD (fun y => (z y θ)⁻¹) x v =
      -((z x θ)⁻¹ * (z x θ)⁻¹) * spaceD (fun y => z y θ) x v := by
  have h := ((hasDerivAt_inv h0).comp_hasFDerivAt x.2 (hz.hasFDerivAt hx θ)).fderiv
  change fderiv ℝ (Inv.inv ∘ fun y => z (x.1,y) θ) x.2 v = _
  rw [h]
  change -(z x θ ^ 2)⁻¹ * spaceD (fun y => z y θ) x v = _
  rw [sq,mul_inv]

/-! ### Amplitudes of size `M` -/

variable (F : SliceFrame X.datum.slab)

/-- `z` is smooth, `|z| ≤ M`, and the derivatives of `z` along the frame have own norm at most
`M`. -/
structure Slopes (z : ℝ × Space → Sphere → ℝ) (M : ℝ) : Prop where
  smooth : SmoothAmp S z
  nonneg : 0 ≤ M
  le : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ θ, |z x θ| ≤ M
  own : ∀ k, X.Own (fun x θ => spaceD (fun y => z y θ) x (F.E k x)) M

namespace Slopes

variable {X F}

theorem mono (h : X.Slopes F z M) (hM : M ≤ N) : X.Slopes F z N :=
  ⟨h.smooth,h.nonneg.trans hM,fun x hx θ => (h.le x hx θ).trans hM,fun k => (h.own k).mono hM⟩

theorem congr (h : X.Slopes F z M)
    (he : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ θ, w x θ = z x θ) : X.Slopes F w M where
  smooth := h.smooth.congr he
  nonneg := h.nonneg
  le x hx θ := by
    rw [he x hx θ]
    exact h.le x hx θ
  own k := (h.own k).congr fun x hx θ => by
    rw [spaceD,spaceD,show (fun y => w (x.1,y) θ) = fun y => z (x.1,y) θ from
      funext fun y => he (x.1,y) hx θ]

theorem neg (h : X.Slopes F z M) : X.Slopes F (fun x θ => -z x θ) M where
  smooth := h.smooth.neg
  nonneg := h.nonneg
  le x hx θ := (abs_neg _).trans_le (h.le x hx θ)
  own k := (h.own k).neg.congr fun x _ θ => slope_neg z x θ _

theorem mul (hz : X.Slopes F z M) (hw : X.Slopes F w N) :
    X.Slopes F (fun x θ => z x θ * w x θ) (2 * (M * N)) where
  smooth := hz.smooth.mul hw.smooth
  nonneg := mul_nonneg zero_le_two (mul_nonneg hz.nonneg hw.nonneg)
  le x hx θ := by
    rw [abs_mul]
    have h := mul_le_mul (hz.le x hx θ) (hw.le x hx θ) (abs_nonneg _) hz.nonneg
    have h' := mul_nonneg hz.nonneg hw.nonneg
    linarith
  own k := by
    have h1 := (hw.own k).mul hz.smooth hz.nonneg hz.le
    have h2 := (hz.own k).mul hw.smooth hw.nonneg hw.le
    refine ((h1.add h2).congr fun x hx θ => slope_mul hz.smooth hw.smooth hx θ _).mono
      (le_of_eq ?_)
    ring

variable (X F) in
theorem one : X.Slopes F (fun _ _ => 1) 1 where
  smooth := .const 1
  nonneg := zero_le_one
  le _ _ _ := by rw [abs_one]
  own k := (Own.zero X).mono zero_le_one |>.congr fun x _ θ => by
    rw [spaceD,fderiv_fun_const]
    rfl

theorem inv (hz : X.Slopes F z M) (h : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ θ, N⁻¹ ≤ z x θ)
    (hN : 0 < N) : X.Slopes F (fun x θ => (z x θ)⁻¹) (N + N * N * M) := by
  have h0 (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) (θ : Sphere) : 0 < z x θ :=
    (inv_pos.mpr hN).trans_le (h x hx θ)
  have hs := hz.smooth.inv fun x hx θ => (h0 x hx θ).ne'
  have hb (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) (θ : Sphere) : (z x θ)⁻¹ ≤ N :=
    inv_le_of_inv_le₀ hN (h x hx θ)
  have hi (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) (θ : Sphere) : 0 < (z x θ)⁻¹ :=
    inv_pos.mpr (h0 x hx θ)
  have hM := mul_nonneg (mul_nonneg hN.le hN.le) hz.nonneg
  refine ⟨hs,add_nonneg hN.le hM,fun x hx θ => ?_,fun k => ?_⟩
  · rw [abs_of_pos (hi x hx θ)]
    exact (hb x hx θ).trans (le_add_of_nonneg_right hM)
  · refine (((hz.own k).mul (a := fun x θ => -((z x θ)⁻¹ * (z x θ)⁻¹)) (A := N * N)
      (hs.mul hs).neg (mul_nonneg hN.le hN.le) fun x hx θ => ?_).congr fun x hx θ =>
        slope_inv hz.smooth hx θ (h0 x hx θ).ne' _).mono (le_add_of_nonneg_left hN.le)
    rw [abs_neg,abs_of_pos (mul_pos (hi x hx θ) (hi x hx θ))]
    exact mul_le_mul (hb x hx θ) (hb x hx θ) (hi x hx θ).le hN.le

end Slopes

/-- The components of the unit normal in the frame are at most one. -/
theorem component_le (hx : x.1 ∈ Icc 0 S) (θ : Sphere) (k : Fin 3) :
    |X.datum.slab.slice x (X.N x θ) (F.E k x)| ≤ 1 := by
  obtain ⟨e,he,ho⟩ := F.exists_basis_at hx
  have h1 := ho.squared (X.N x θ)
  have h2 : X.datum.slab.slice x (X.N x θ) (F.E k x) = e.repr (X.N x θ) k := by
    rw [← ho.coord,he]
    rfl
  have h3 : (X.datum.slab.slice x).toBilinForm (X.N x θ) (X.N x θ) = 1 :=
    (X.optical hx θ).2.2.2.2.2
  rw [h3] at h1
  have h4 : X.datum.slab.slice x (X.N x θ) (F.E k x) ^ 2 ≤ 1 := by
    rw [h1,h2]
    exact Finset.single_le_sum (f := fun k => e.repr (X.N x θ) k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
  exact abs_le_one_iff_mul_self_le_one.mpr (by rwa [← sq])

/-- A bound for the length of the slice gradient controls the derivatives along the frame. -/
theorem Own.of_gradient (hz : SmoothAmp S z) (hM : 0 ≤ M)
    (h : X.ownNorm (fun x θ => ‖X.opticalSlab.gradLength (fun q => z q θ) x‖ₑ) ≤
      ENNReal.ofReal M) (k : Fin 3) :
    X.Own (fun x θ => spaceD (fun y => z y θ) x (F.E k x)) M := by
  refine .of_le ((hz.spaceD X.datum.pos).apply (.of_space (X.frame_contDiff F k))) hM h
    fun x hx θ => ?_
  refine sq_le_sq.mp ?_
  rw [X.gradLength_frame F hx]
  exact Finset.single_le_sum (f := fun k => spaceD (fun y => z y θ) x (F.E k x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- The density has size `K² + C_ρ`. -/
theorem rho_slopes (h1 : X.inputSize ≤ 1) :
    X.Slopes F (fun x _ => X.rho x) (C.K ^ 2 + densityConstant C) where
  smooth := .of_space X.rho_smooth
  nonneg := add_nonneg (sq_nonneg _) densityConstant_nonneg
  le x hx _ := by
    rw [abs_of_pos (X.rho_pos hx)]
    exact (X.rho_bounds hx).2.trans (le_add_of_nonneg_right densityConstant_nonneg)
  own k := (X.rho_own F k).mono ((mul_le_of_le_one_right densityConstant_nonneg h1).trans
    (le_add_of_nonneg_left (sq_nonneg _)))

end SignedPrefix

end Curvature.Aggregation
