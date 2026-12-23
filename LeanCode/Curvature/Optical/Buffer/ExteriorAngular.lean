import Curvature.Optical.Buffer.MixedAngular
import Curvature.Optical.Buffer.PreparedExterior
import Curvature.Optical.PhaseSlab.AngularLengths

/-!
# Angular and spatial derivatives of the exterior phase

For `st:fd115-1:exterior-input`. On the annulus `A_R` the exterior phase proposition bounds the
derivatives of `u-t-⟨x,ω⟩`, `b-1` and `m-ω` with `m = D_xu`. The inclusion of the sphere contributes
its Hessian `-σω`, and `N = -G(bm)` with an operator `G = g_t⁻¹` which does not depend on the angle.
The product and inverse rules then bound the Hessians of `N` and `b⁻¹`.
-/

open Filter Module Set Manifold Matrix
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Exterior (radius enlargedEnvelope)
open Exterior.RoundJets (joint mixed)
open Initial.CapArea (Frame)
open NormalData (momentum column column_apply)
open PhaseSlab (roundH length₁ length₂ normalH planeBasis)
open Sobolev (axis MultiIndex)
open Weighted (degree)
open scoped Matrix.Norms.Frobenius

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) {t : ℝ}

/-- `b = (mᵀGm)^{-1/2}` with `m = D_xu` and `G = g_t⁻¹`. -/
theorem lapse_flat (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) : B.b (t,x) θ =
    Exterior.Star.β (coefMatrix (B.slab.slice (t,x)))⁻¹ (momentum B.u t x θ) := by
  have h3 : B.phase.gradU (t,x) θ = euclideanOperator (coefMatrix (B.slab.slice (t,x)))⁻¹
      (momentum B.u t x θ) := B.grad_matrix ht (B.phase.phase θ) x
  have h4 : B.slab.slice (t,x) (B.phase.gradU (t,x) θ) (B.phase.gradU (t,x) θ) =
      Exterior.Star.μ (coefMatrix (B.slab.slice (t,x)))⁻¹ (momentum B.u t x θ) := by
    rw [PhaseSlab.grad_pair B.phase (p := (t,x)) ht,PhaseSlab.dx,mvfderiv,mfderiv_eq_fderiv,
      Exterior.Star.μ,← h3]
    exact (column_apply (fderiv ℝ (fun y => B.u (t,y,θ)) x) _).symm
  have h5 : B.slab.rate (t,x) (B.phase.phase θ) = √(B.slab.slice (t,x) (B.phase.gradU (t,x) θ)
      (B.phase.gradU (t,x) θ)) := B.phase.equation (t,x) ht θ (mem_univ _)
  change (B.slab.rate (t,x) (B.phase.phase θ))⁻¹ = _
  rw [h5,h4]
  rfl

/-- `N = -G(bm)`. -/
theorem normal_flat (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    PhaseSlab.normal B.phase (t,x) θ = -euclideanOperator (coefMatrix (B.slab.slice (t,x)))⁻¹
      (B.b (t,x) θ • momentum B.u t x θ) := by
  have h3 : B.phase.gradU (t,x) θ = euclideanOperator (coefMatrix (B.slab.slice (t,x)))⁻¹
      (momentum B.u t x θ) := B.grad_matrix ht (B.phase.phase θ) x
  rw [map_smul,← h3]
  rfl

/-- `|Gy|_g ≤ √Λ|y|`. -/
theorem inverse_length (ht : t ∈ Icc 0 S) (hΛ : 0 < Λ) (x y : Space) :
    √(B.slab.slice (t,x) (euclideanOperator (coefMatrix (B.slab.slice (t,x)))⁻¹ y)
      (euclideanOperator (coefMatrix (B.slab.slice (t,x)))⁻¹ y)) ≤ √Λ * ‖y‖ := by
  let F := B.slab.slice (t,x)
  let z := euclideanOperator (coefMatrix F)⁻¹ y
  have hi : F.IsInvertible := by
    have h := RicciCoordinates.form_invertible (B.coef_definite ht x).det_pos.ne'
    rwa [form_eq] at h
  have h0 : column (innerSL ℝ y) = y :=
    ext_inner_right ℝ fun w : Space => column_apply (innerSL ℝ y) w
  have h1 : z = F.inverse (innerSL ℝ y) := by
    rw [coef_inverse (B.slice_symm ht x) (B.coef_definite ht x),h0]
  have h2 : F z z = ⟪y,z⟫ := by
    have h := congrArg (fun p : Space →L[ℝ] ℝ => p z) (hi.self_apply_inverse (innerSL ℝ y))
    rw [← h1] at h
    exact h
  have h3 : Λ⁻¹ * ‖z‖^2 ≤ ‖y‖ * ‖z‖ :=
    (B.lower t ht x z).trans (h2.trans_le (real_inner_le_norm _ _))
  have h4 : ‖z‖ ≤ Λ * ‖y‖ := by
    by_cases hz : ‖z‖ = 0
    · rw [hz]
      positivity
    · have h5 : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [inv_mul_le_iff₀ hΛ,sq,← mul_assoc] at h3
      exact le_of_mul_le_mul_right h3 h5
  change √(F z z) ≤ _
  rw [h2]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,(real_inner_le_norm _ _).trans ?_⟩
  rw [mul_pow,Real.sq_sqrt hΛ.le]
  nlinarith [norm_nonneg y,norm_nonneg z]

end BufferSlab

namespace PreparedBuffer

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : Preparation p} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀) {t : ℝ}

theorem radius_rpow_le_one (j : ℕ) {a : ℝ} (ha : a ≤ 0) : radius j ^ a ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (Exterior.PhaseScales.one_le_radius j) ha

/-- The record of the phase proposition for the buffer. -/
abbrev flat : Exterior.ScaledPhase P.par.Λ 1 (3/2) S :=
  Exterior.Phase.original D.normal_prefix.input D.phaseInput

theorem flat_metric (ht : t ∈ Icc 0 S) (x : Space) :
    D.flat.g (t,x) = coefMatrix (D.slab.slice (t,x)) := D.fields_spatial D.e ht x

theorem flat_second (ht : t ∈ Icc 0 S) :
    Exterior.WaveFormula.k D.flat t = fun x => coefMatrix (D.slab.k (t,x)) := by
  have h := D.normal_prefix.input.phase_k D.phaseInput le_rfl ht
  exact h.trans (funext fun x => D.fields_k D.e ht x)

theorem flat_b (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    Exterior.WaveFormula.b D.flat t x θ = D.b (t,x) θ := by
  rw [Exterior.WaveFormula.b,flat_metric D ht,D.lapse_flat ht]
  rfl

theorem flat_lapse (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    Exterior.Phase.lapse D.flat t (x,θ) = D.b (t,x) θ - 1 :=
  congrArg (· - 1) (D.flat_b ht x θ)

/-! ### The envelope -/

theorem envelope_nonneg (j : ℕ) : 0 ≤ enlargedEnvelope η D.e j :=
  Exterior.enlargedEnvelope_nonneg D.exterior.nonneg j

/-- `E_R ≤ K_e + 1`. -/
theorem envelope_le (j : ℕ) : enlargedEnvelope η D.e j ≤ P.par.K + 1 := by
  have hK := zero_le_one.trans P.par.size
  have hη := D.η_mem
  have h1 : D.e j ^ 2 ≤ (P.par.K*η)^2 :=
    (Finset.single_le_sum (f := fun i => D.e i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (D.exterior.square (j+1))
  have h2 : D.e j ≤ P.par.K*η := le_of_sq_le_sq h1 (mul_nonneg hK hη.1)
  have h3 : ((2:ℝ)^j)^(-(1/2:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ one_le_two) (by norm_num)
  have h4 : η^2 * ((2:ℝ)^j)^(-(1/2:ℝ)) ≤ 1 := by
    refine (mul_le_mul (pow_le_one₀ hη.1 hη.2) h3 (by positivity) zero_le_one).trans_eq (one_mul _)
  have h5 : P.par.K*η ≤ P.par.K := mul_le_of_le_one_right hK hη.2
  unfold enlargedEnvelope
  linarith

/-! ### Angular derivatives at a fixed point -/

section Angular

variable {j : ℕ} (hj : P.R ≤ radius j) (ht : t ∈ Icc 0 S) {x : Space}
    (hx : x ∈ Exterior.annulus (radius j)) (θ : Sphere)
include hj ht hx

/-- The estimates of the phase proposition on the annulus, for the mixed derivatives of order at
most `m`. -/
theorem phase_annulus {m : ℕ} (hm : 1 ≤ m) (b : Frame θ) (γ : MultiIndex 3) (k : ℕ)
    (hk : degree γ + k ≤ m) :
    (Exterior.RoundJets.length b (mixed (Exterior.Phase.rho D.flat t) γ k x θ) ≤
        P.C m * radius j ^ (-(1/2:ℝ) - (degree γ:ℝ)) * enlargedEnvelope η D.e j ∧
      Exterior.RoundJets.length b (mixed (Exterior.Phase.lapse D.flat t) γ k x θ) ≤
        P.C m * radius j ^ (-(1/2:ℝ) - (degree γ:ℝ)) * enlargedEnvelope η D.e j) ∧
    Exterior.RoundJets.length b (mixed (Exterior.Phase.momentum D.flat t) γ k x θ) ≤
      P.C m * radius j ^ (-(3/2:ℝ) - (degree γ:ℝ)) * enlargedEnvelope η D.e j := by
  have hR := Exterior.radius_pos j
  have h := ((D.phase_conclusion j (P.Rext_le.trans hj)).1 m hm).bounds t ht x
    (by linarith [hx.1]) (by linarith [hx.2]) θ b γ k hk
  have h1 : 0 ≤ Exterior.RoundJets.length b (mixed (Exterior.Phase.rho D.flat t) γ k x θ) :=
    Real.sqrt_nonneg _
  have h2 : 0 ≤ Exterior.RoundJets.length b (mixed (Exterior.Phase.lapse D.flat t) γ k x θ) :=
    Real.sqrt_nonneg _
  exact ⟨⟨(le_add_of_nonneg_right h2).trans h.1,(le_add_of_nonneg_left h1).trans h.1⟩,h.2⟩

omit hj hx in
theorem flat_momentum_smooth : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞
    (fun ν => Exterior.Phase.momentum D.flat t (x,ν)) θ :=
  (Exterior.Phase.smooth_momentum D.flat ht).contMDiffAt.comp θ
    (contMDiffAt_const.prodMk contMDiffAt_id)

omit hj hx in
theorem lapse_angle_smooth : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => D.b (t,x) ν) θ := by
  let F : Space × Sphere → ℝ := fun z => Exterior.WaveFormula.b D.flat t z.1 z.2
  have h1 : ContMDiffAt (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ F (x,θ) :=
    (Exterior.Phase.smooth_b D.flat ht).contMDiffAt
  have h : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (F ∘ fun ν : Sphere => (x,ν)) θ :=
    h1.comp θ (contMDiffAt_const.prodMk contMDiffAt_id)
  have he : (fun ν => D.b (t,x) ν) = F ∘ fun ν : Sphere => (x,ν) :=
    funext fun ν => (D.flat_b ht x ν).symm
  rw [he]
  exact h

omit hj ht hx in
theorem momentum_split (t : ℝ) (x : Space) : momentum D.u t x =
    fun ν => Exterior.Phase.momentum D.flat t (x,ν) + ν.val :=
  funext fun _ => (sub_add_cancel _ _).symm

omit hj hx in
theorem lapse_near : D.b (t,x) θ ∈ Icc (1/2:ℝ) 2 ∧
    length₁ (.mul ℝ ℝ) (angularD (fun ν => D.b (t,x) ν) θ) ≤ 1 := by
  have h := D.normalized.close t ht x θ
  have hh := D.h_mem
  have h1 := abs_le.mp (show |D.b (t,x) θ - 1| ≤ 1/2 by
    linarith [norm_nonneg (D.db (t,x) θ),D.gramDefect_nonneg (t,x) θ,hh.2])
  have h2 : ‖D.db (t,x) θ‖ ≤ 1/2 := by
    linarith [abs_nonneg (D.b (t,x) θ - 1),D.gramDefect_nonneg (t,x) θ,hh.2]
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  refine (PhaseSlab.length₁_le_norm PhaseSlab.scalar_sq _).trans ?_
  have h3 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩
  calc √2 * ‖D.db (t,x) θ‖ ≤ 2 * (1/2) := mul_le_mul h3 h2 (norm_nonneg (D.db (t,x) θ)) zero_le_two
    _ = 1 := by norm_num

/-- The first two angular derivatives of `b` and `m = D_xu` at a point of the annulus. -/
theorem angular_jets :
    length₂ (.mul ℝ ℝ) (roundH (fun ν => D.b (t,x) ν) θ) ≤ P.C 2 * (P.par.K+1) ∧
    ‖momentum D.u t x θ‖ ≤ 5/4 ∧
    length₁ (innerSL ℝ) (angularD (momentum D.u t x) θ) ≤ P.C 2 * (P.par.K+1) + √2 ∧
    length₂ (innerSL ℝ) (roundH (momentum D.u t x) θ) ≤ P.C 2 * (P.par.K+1) + √2 := by
  have hC := (P.positive 2 one_le_two).le
  have hE := D.envelope_nonneg j
  have hs (a : ℝ) (ha : a ≤ 0) : P.C 2 * radius j ^ a * enlargedEnvelope η D.e j ≤
      P.C 2 * (P.par.K+1) := by
    have h1 : P.C 2 * radius j ^ a ≤ P.C 2 := mul_le_of_le_one_right hC (radius_rpow_le_one j ha)
    exact mul_le_mul h1 (D.envelope_le j) hE hC
  have h1 := (D.phase_annulus hj ht hx θ one_le_two (planeBasis θ) 0 2 (by simp)).1.2
  have h2 := (D.phase_annulus hj ht hx θ one_le_two (planeBasis θ) 0 1 (by simp)).2
  have h3 := (D.phase_annulus hj ht hx θ one_le_two (planeBasis θ) 0 2 (by simp)).2
  have hm := D.flat_momentum_smooth ht (x := x) θ
  have hb := D.lapse_angle_smooth ht (x := x) θ
  have hp := PhaseSlab.position_smooth θ
  have he : (fun ν => Exterior.Phase.lapse D.flat t (x,ν)) = fun ν => D.b (t,x) ν - 1 :=
    funext fun ν => D.flat_lapse ht x ν
  have hb' : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => D.b (t,x) ν - 1) θ := hb.sub contMDiffAt_const
  rw [mixed_none,he,roundJet_length_two PhaseSlab.scalar_sq hb'] at h1
  rw [mixed_none,roundJet_length_one PhaseSlab.euclid_sq hm] at h2
  rw [mixed_none,roundJet_length_two PhaseSlab.euclid_sq hm] at h3
  rw [PhaseSlab.roundH_sub_const] at h1
  have ha := PhaseSlab.angular_jets_add hm hp
  have hn : ‖Exterior.Phase.momentum D.flat t (x,θ)‖ ≤ 1/4 :=
    ((D.phase_conclusion j (P.Rext_le.trans hj)).1 2 one_le_two).small t ht x
      (by linarith [hx.1,Exterior.radius_pos j]) (by linarith [hx.2,Exterior.radius_pos j]) θ
  refine ⟨h1.trans (hs _ (by rw [Weighted.degree_zero]; norm_num)),?_,?_,?_⟩
  · rw [D.momentum_split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_eq_of_mem_sphere θ]
    linarith
  · rw [D.momentum_split,ha.1]
    refine (PhaseSlab.length₁_add_le PhaseSlab.euclid_sq _ _).trans ?_
    rw [PhaseSlab.length_position.1]
    exact add_le_add_left (h2.trans (hs _ (by rw [Weighted.degree_zero]; norm_num))) _
  · rw [D.momentum_split,ha.2]
    refine (PhaseSlab.length₂_add_le PhaseSlab.euclid_sq _ _).trans ?_
    rw [PhaseSlab.length_position.2]
    exact add_le_add_left (h3.trans (hs _ (by rw [Weighted.degree_zero]; norm_num))) _

/-- The first display: the Hessians of `N` and `b⁻¹` and the differential of `b⁻¹`. -/
theorem normal_jets : length₂ (D.slab.slice (t,x)) (normalH D.phase (t,x) θ) +
      length₂ (.mul ℝ ℝ) (roundH (fun ν => (D.b (t,x) ν)⁻¹) θ) +
      length₁ (.mul ℝ ℝ) (angularD (fun ν => (D.b (t,x) ν)⁻¹) θ) ≤
    √P.par.Λ * (6 * (P.C 2 * (P.par.K+1)) + 8) + (4 * (P.C 2 * (P.par.K+1)) + 20) := by
  let M := P.C 2 * (P.par.K+1)
  have hM : 0 ≤ M := mul_nonneg (P.positive 2 one_le_two).le
    (by linarith [zero_le_one.trans P.par.size])
  have hΛ : 0 < P.par.Λ := zero_lt_one.trans_le P.par.ellipticity
  obtain ⟨h1,h2,h3,h4⟩ := D.angular_jets hj ht hx θ
  obtain ⟨hb,hd⟩ := D.lapse_near ht (x := x) θ
  have hb' := D.lapse_angle_smooth ht (x := x) θ
  have h0 : 0 < D.b (t,x) θ := (by norm_num : (0:ℝ) < 1/2).trans_le hb.1
  have hs : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩
  have hm : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ (momentum D.u t x) θ := by
    rw [D.momentum_split]
    exact (D.flat_momentum_smooth ht (x := x) θ).add (PhaseSlab.position_smooth θ)
  have hn : length₂ (D.slab.slice (t,x)) (normalH D.phase (t,x) θ) ≤
      √P.par.Λ * (6*M+8) := by
    let G := euclideanOperator (coefMatrix (D.slab.slice (t,x)))⁻¹
    have he : (fun ν => PhaseSlab.normal D.phase (t,x) ν) =
        fun ν => (-G) (D.b (t,x) ν • momentum D.u t x ν) :=
      funext fun ν => D.normal_flat ht x ν
    have h5 := hb'.smul hm
    have h6 : length₂ (D.slab.slice (t,x)) (normalH D.phase (t,x) θ) ≤ √P.par.Λ *
        length₂ (innerSL ℝ) (roundH (fun ν => D.b (t,x) ν • momentum D.u t x ν) θ) := by
      refine PhaseSlab.length₂_le_mul PhaseSlab.euclid_sq (Real.sqrt_nonneg _) fun v e => ?_
      rw [normalH,he,PhaseSlab.roundH_clm (f := fun ν => D.b (t,x) ν • momentum D.u t x ν) (-G) h5]
      change √(D.slab.slice (t,x) (-G _) (-G _)) ≤ _
      rw [map_neg,map_neg,_root_.neg_apply,neg_neg]
      exact D.inverse_length ht hΛ x _
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine (PhaseSlab.length₂_roundH_smul hb' hm).trans ?_
    have h7 : |D.b (t,x) θ| * length₂ (innerSL ℝ) (roundH (momentum D.u t x) θ) ≤ 2 * (M+2) :=
      mul_le_mul (abs_le.mpr ⟨by linarith [hb.1],hb.2⟩) (h4.trans (add_le_add_right hs _))
        (PhaseSlab.length₂_nonneg _ _) zero_le_two
    have h8 : length₂ (.mul ℝ ℝ) (roundH (fun ν => D.b (t,x) ν) θ) * ‖momentum D.u t x θ‖ ≤
        M * (5/4) := mul_le_mul h1 h2 (norm_nonneg _) hM
    have h9 : length₁ (.mul ℝ ℝ) (angularD (fun ν => D.b (t,x) ν) θ) *
        length₁ (innerSL ℝ) (angularD (momentum D.u t x) θ) ≤ 1 * (M+2) :=
      mul_le_mul hd (h3.trans (add_le_add_right hs _)) (PhaseSlab.length₁_nonneg _ _) zero_le_one
    linarith
  obtain ⟨hi1,hi2⟩ := PhaseSlab.length_inverse hb' h0.ne'
  have h5 : (D.b (t,x) θ ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith [hb.1]
  have h6 : (|D.b (t,x) θ| ^ 3)⁻¹ ≤ 8 := by
    rw [abs_of_pos h0,inv_le_comm₀ (by positivity) (by norm_num)]
    have := pow_le_pow_left₀ (by norm_num) hb.1 3
    norm_num at this ⊢
    exact this
  have h7 : length₁ (.mul ℝ ℝ) (angularD (fun ν => (D.b (t,x) ν)⁻¹) θ) ≤ 4 := by
    rw [hi1]
    exact (mul_le_mul h5 hd (PhaseSlab.length₁_nonneg _ _) (by norm_num)).trans_eq (by norm_num)
  have h8 : length₂ (.mul ℝ ℝ) (roundH (fun ν => (D.b (t,x) ν)⁻¹) θ) ≤ 4*M + 16 := by
    refine hi2.trans (add_le_add (mul_le_mul h5 h1 (PhaseSlab.length₂_nonneg _ _) (by norm_num)) ?_)
    have h9 : length₁ (.mul ℝ ℝ) (angularD (fun ν => D.b (t,x) ν) θ) ^ 2 ≤ 1 :=
      pow_le_one₀ (PhaseSlab.length₁_nonneg _ _) hd
    calc 2 * (|D.b (t,x) θ| ^ 3)⁻¹ * length₁ (.mul ℝ ℝ) (angularD (fun ν => D.b (t,x) ν) θ) ^ 2 ≤
          2 * 8 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h6 zero_le_two) h9 (sq_nonneg _)
            (by norm_num)
      _ = 16 := by norm_num
  linarith

/-- The third display: `|m|_e + |d_ωm|_e`. -/
theorem momentum_jets : ‖momentum D.u t x θ‖ +
    length₁ (innerSL ℝ) (angularD (momentum D.u t x) θ) ≤ P.C 2 * (P.par.K+1) + 4 := by
  obtain ⟨-,h2,h3,-⟩ := D.angular_jets hj ht hx θ
  have hs : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩
  linarith

/-- The fourth display: `|∂_xm|_e + |d_ω∂_xm|_e`. -/
theorem gradient_jets : cartesianPartials 1 (fun y => momentum D.u t y θ) x +
      √(∑ i, length₁ (innerSL ℝ)
        (angularD (fun ν => fderiv ℝ (fun y => momentum D.u t y ν) x (axis i)) θ) ^ 2) ≤
    4 * P.C 2 * radius j ^ (-(5/2:ℝ)) * enlargedEnvelope η D.e j := by
  let F := Exterior.Phase.momentum D.flat t
  let N := P.C 2 * radius j ^ (-(5/2:ℝ)) * enlargedEnvelope η D.e j
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (P.positive 2 one_le_two).le
    (Real.rpow_nonneg (Exterior.radius_pos j).le _)) (D.envelope_nonneg j)
  have hF : ContDiffOn ℝ ∞ (Initial.Cap.Outer.lift F) (univ ×ˢ ({0} : Set Space)ᶜ) :=
    Exterior.RoundJets.lift_smooth (Exterior.Phase.smooth_momentum D.flat ht).contMDiffOn
  have hd (i : Fin 3) : degree (Mixed.unitIndex i) = 1 := by
    simp [degree,Mixed.unitIndex]
  have hu (i : Fin 3) (k : ℕ) (hk : k ≤ 1) :
      Exterior.RoundJets.length (planeBasis θ) (mixed F (Mixed.unitIndex i) k x θ) ≤ N := by
    have h := (D.phase_annulus hj ht hx θ one_le_two (planeBasis θ) (Mixed.unitIndex i) k
      (by rw [hd]; omega)).2
    rw [hd] at h
    refine h.trans_eq ?_
    norm_num [N]
  have he (ν : Sphere) : fderiv ℝ (fun y => momentum D.u t y ν) x =
      fderiv ℝ (fun y => F (y,ν)) x := by
    have h1 : (fun y => momentum D.u t y ν) = fun y => F (y,ν) + ν.val :=
      funext fun y => congrFun (D.momentum_split t y) ν
    rw [h1,fderiv_add_const]
  have h1 : cartesianPartials 1 (fun y => momentum D.u t y θ) x ≤ √3 ^ 1 * N := by
    rw [cartesianPartials_one,he]
    refine (ordered_count (r := 1) hN (n := fun I => ‖fderiv ℝ (fun y => F (y,θ)) x (axis (I 0))‖)
      (fun _ => norm_nonneg _) fun I => ?_).trans' (le_of_eq ?_)
    · have h2 := hu (I 0) 0 zero_le_one
      rwa [mixed_cartesian isOpen_univ hF (mem_univ x),Weighted.coordinateDirections_unit] at h2
    · rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
      rfl
  have h2 : √(∑ i, length₁ (innerSL ℝ)
      (angularD (fun ν => fderiv ℝ (fun y => momentum D.u t y ν) x (axis i)) θ) ^ 2) ≤
        √3 ^ 1 * N := by
    refine (ordered_count (r := 1) hN (n := fun I => length₁ (innerSL ℝ)
      (angularD (fun ν => fderiv ℝ (fun y => momentum D.u t y ν) x (axis (I 0))) θ))
      (fun _ => PhaseSlab.length₁_nonneg _ _) fun I => ?_).trans' (le_of_eq ?_)
    · have h3 := hu (I 0) 1 le_rfl
      refine le_of_eq_of_le ?_ h3
      have h4 : (fun ν => fderiv ℝ (fun y => momentum D.u t y ν) x (axis (I 0))) =
          fun ν => fderiv ℝ (fun y => F (y,ν)) x (axis (I 0)) := funext fun ν => by rw [he]
      rw [h4,mixed_unit,Exterior.RoundJets.length,length₁]
      refine congrArg Real.sqrt ?_
      rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [PhaseSlab.euclid_sq,angular_partial isOpen_univ hF (mem_univ x) (axis (I 0))
        (planeBasis θ a) (w := fun _ => (planeBasis θ a).val) rfl]
      rfl
    · rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
      rfl
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩
  rw [pow_one] at h1 h2
  have h4 : √3 * N ≤ 2 * N := mul_le_mul_of_nonneg_right h3 hN
  calc _ ≤ 2*N + 2*N := add_le_add (h1.trans h4) (h2.trans h4)
    _ = _ := by simp only [N]; ring

/-- The derivatives of all orders of the phase. -/
theorem phase_orders (r l : ℕ) (b : Frame θ) :
    roundPartials r l (fun z => D.u (t,z.1,z.2) - t - ⟪z.1,z.2.val⟫) x b ≤
      √3 ^ r * P.C (max 1 (r+l)) * radius j ^ (-(1/2:ℝ) - r) * enlargedEnvelope η D.e j := by
  have hm : 1 ≤ max 1 (r+l) := le_max_left _ _
  have hF : ContDiffOn ℝ ∞ (Initial.Cap.Outer.lift (Exterior.Phase.rho D.flat t))
      (univ ×ˢ ({0} : Set Space)ᶜ) :=
    Exterior.RoundJets.lift_smooth (Exterior.Phase.smooth_rho D.flat ht).contMDiffOn
  have hs : IsOpen ((univ : Set Space) ×ˢ ({0} : Set Space)ᶜ) :=
    isOpen_univ.prod isClosed_singleton.isOpen_compl
  have hg : ContDiffOn ℝ ∞ (fun y => joint (Exterior.Phase.rho D.flat t) l (y,θ.val)) univ :=
    (Exterior.RoundJets.joint_smooth hs hF l).comp (contDiffOn_id.prodMk contDiffOn_const)
      fun _ _ => ⟨mem_univ _,ne_zero_of_mem_unit_sphere θ⟩
  have h := roundPartials_le (r := r) (F := Exterior.Phase.rho D.flat t) b isOpen_univ hg
    (mem_univ x) (C := P.C (max 1 (r+l)) * radius j ^ (-(1/2:ℝ) - r) * enlargedEnvelope η D.e j)
    (mul_nonneg (mul_nonneg (P.positive _ hm).le (Real.rpow_nonneg (Exterior.radius_pos j).le _))
      (D.envelope_nonneg j)) fun γ hγ => by
        have h1 := (D.phase_annulus hj ht hx θ hm b γ l (by rw [hγ]; exact le_max_right _ _)).1.1
        rwa [hγ] at h1
  refine h.trans_eq ?_
  ring

end Angular

end PreparedBuffer
end Curvature.Optical.Buffer
