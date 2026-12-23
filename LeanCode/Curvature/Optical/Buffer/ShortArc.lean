import Curvature.AngularCutoff.Arcs.Real
import Curvature.AngularCutoff.Arcs.Segment
import Curvature.AngularCutoff.Chord
import Curvature.Geometry.AlongMap
import Curvature.Optical.NormalizedPhase.Labels
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Geometry of the short angular arc

Lemma `st:fm093-1:short-arc`. The arc from `ω = α` to ν is `γ(r) = cos r ω + sin r e`.
The frame `(γ̇,ω×e)` and its constant orthogonal changes are restrictions of smooth tangent fields
of the sphere. Along the arc their ambient derivative is a multiple of `γ`, so its projection to the
tangent plane vanishes and the frame is parallel.
-/

open Set Module Manifold
open scoped ContDiff Manifold RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere ChartPlane planeAt planeAt_eq planeAt_finrank identifyPlane tangentIncl
  roundAngle greatCircle roundLength PiecewiseC1)
open AngularCutoff.Arcs (field field_smooth cartesian_field connection_ambient project_tangent)
open Coarea.Polar (round_riemannian)
open Initial.CapArea (project)
open NormalizedPhase (AngularBasis)

/-- The cross product of ℝ³. -/
def cross (a b : Space) : Space := WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

private theorem inner_three (a b : Space) : ⟪a,b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  ring

private theorem cross_coords (a b : Space) : cross a b 0 = a 1 * b 2 - a 2 * b 1 ∧
    cross a b 1 = a 2 * b 0 - a 0 * b 2 ∧ cross a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross,cross_apply]

theorem cross_left (a b : Space) : ⟪a,cross a b⟫ = 0 := by
  obtain ⟨h0,h1,h2⟩ := cross_coords a b
  rw [inner_three,h0,h1,h2]
  ring

theorem cross_right (a b : Space) : ⟪b,cross a b⟫ = 0 := by
  obtain ⟨h0,h1,h2⟩ := cross_coords a b
  rw [inner_three,h0,h1,h2]
  ring

theorem cross_norm {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : ⟪a,b⟫ = 0) :
    ‖cross a b‖ = 1 := by
  have k (x : Space) (hx : ‖x‖ = 1) : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
    rw [← inner_three,real_inner_self_eq_norm_sq,hx,one_pow]
  obtain ⟨h0,h1,h2⟩ := cross_coords a b
  have ka := k a ha
  have kb := k b hb
  rw [inner_three] at h
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq,inner_three,h0,h1,h2]
  linear_combination (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * ka + kb -
    (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * h

/-- Two distinct angles with chord at most `1/64`. -/
structure ShortPair (α ν : Sphere) : Prop where
  pos : 0 < ‖α.val - ν.val‖
  le : ‖α.val - ν.val‖ ≤ 1/64

/-- The direction `e = (ν - (α·ν)α)/sin ℓ` with `ℓ = arccos (α·ν)`. -/
def arcDir (α ν : Sphere) : Space :=
  (Real.sin (roundAngle α ν))⁻¹ • (ν.val - ⟪α.val,ν.val⟫ • α.val)

namespace ShortPair

variable {α ν : Sphere} (h : ShortPair α ν)

include h in
theorem angle : 0 < roundAngle α ν ∧ roundAngle α ν < π / 2 := by
  have h1 := AngularCutoff.Arcs.inner_chord α ν
  rw [norm_sub_rev] at h1
  have h2 := h.pos
  have h3 := h.le
  exact ⟨Real.arccos_pos.mpr (by rw [h1]; nlinarith),
    Real.arccos_lt_pi_div_two.mpr (by rw [h1]; nlinarith)⟩

include h in
theorem sin_pos : 0 < Real.sin (roundAngle α ν) :=
  Real.sin_pos_of_pos_of_lt_pi h.angle.1 (h.angle.2.trans (by linarith [Real.pi_pos]))

include h in
theorem dir_norm : ‖arcDir α ν‖ = 1 := by
  have h1 := Angular.tangent_residual_norm ν α
  rw [real_inner_comm] at h1
  rw [arcDir,norm_smul,h1,← Real.sin_arccos,norm_inv,Real.norm_of_nonneg h.sin_pos.le]
  exact inv_mul_cancel₀ h.sin_pos.ne'

theorem dir_inner (α ν : Sphere) : ⟪α.val,arcDir α ν⟫ = 0 := by
  rw [arcDir,real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere]
  ring

/-- The arc `γ(r) = cos r α + sin r e`, on the whole real line. -/
def arc (r : ℝ) : Sphere := greatCircle α (arcDir α ν) h.dir_norm (dir_inner α ν) r

theorem arc_apply (r : ℝ) :
    (h.arc r).val = Real.cos r • α.val + Real.sin r • arcDir α ν := rfl

theorem arc_smooth : ContDiff ℝ ∞ fun r => (h.arc r).val :=
  Angular.greatCircle_smooth α _ h.dir_norm (dir_inner α ν)

theorem arc_zero : h.arc 0 = α := Subtype.ext (by simp [arc_apply])

theorem arc_end : h.arc (roundAngle α ν) = ν := by
  refine Subtype.ext ?_
  rw [arc_apply,Angular.cos_roundAngle,arcDir,smul_smul,mul_inv_cancel₀ h.sin_pos.ne',one_smul]
  exact add_sub_cancel _ _

/-- The velocity of the arc. -/
def tangent (α ν : Sphere) (r : ℝ) : Space := -Real.sin r • α.val + Real.cos r • arcDir α ν

theorem arc_deriv (r : ℝ) : HasDerivAt (fun s => (h.arc s).val) (tangent α ν r) r :=
  Angular.greatCircle_hasDerivAt α _ h.dir_norm (dir_inner α ν) r

/-- The second derivative is `-γ`. -/
theorem tangent_deriv (r : ℝ) : HasDerivAt (tangent α ν) (-(h.arc r).val) r := by
  have h1 := ((Real.hasDerivAt_sin r).neg.smul_const α.val).add
    ((Real.hasDerivAt_cos r).smul_const (arcDir α ν))
  convert! h1 using 1
  rw [arc_apply]
  module

theorem arc_inner (r s : ℝ) : ⟪(h.arc r).val,(h.arc s).val⟫ = Real.cos (r - s) := by
  have h1 : ⟪arcDir α ν,α.val⟫ = 0 := by rw [real_inner_comm,dir_inner]
  simp only [arc_apply,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    dir_inner,h1,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,h.dir_norm,Real.cos_sub]
  ring

theorem arc_angle {r s : ℝ} (hr : |r - s| ≤ π) : roundAngle (h.arc r) (h.arc s) = |r - s| := by
  rw [roundAngle,arc_inner,← Real.cos_abs,Real.arccos_cos (abs_nonneg _) hr]

theorem arc_chord {r s : ℝ} (hr : |r - s| ≤ π) :
    ‖(h.arc r).val - (h.arc s).val‖ = 2 * Real.sin (|r - s| / 2) := by
  rw [Angular.chord_eq,h.arc_angle hr]

theorem arc_length (r s : ℝ) : roundLength h.arc r s = s - r := by
  have h1 (t : ℝ) : ‖deriv (fun s => (h.arc s).val) t‖ = 1 :=
    Angular.greatCircle_speed α _ h.dir_norm (dir_inner α ν) t
  simp only [roundLength,h1,intervalIntegral.integral_const,smul_eq_mul,mul_one]

/-- The vectors `γ̇(r)` and `α × e`. -/
def frameVec (α ν : Sphere) (r : ℝ) : Fin 2 → Space := ![tangent α ν r,cross α.val (arcDir α ν)]

private theorem vec_relations (r : ℝ) :
    (⟪(h.arc r).val,tangent α ν r⟫ = 0 ∧ ⟪(h.arc r).val,cross α.val (arcDir α ν)⟫ = 0) ∧
    ⟪tangent α ν r,cross α.val (arcDir α ν)⟫ = 0 ∧ ‖tangent α ν r‖ = 1 := by
  have h1 : ⟪arcDir α ν,α.val⟫ = 0 := by rw [real_inner_comm,dir_inner]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp only [arc_apply,tangent,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,dir_inner,h1,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,
      h.dir_norm]
    ring
  · simp only [arc_apply,inner_add_left,real_inner_smul_left,cross_left,cross_right,mul_zero,
      add_zero]
  · simp only [tangent,inner_add_left,real_inner_smul_left,cross_left,cross_right,mul_zero,
      add_zero]
  · rw [← (h.arc_deriv r).deriv]
    exact Angular.greatCircle_speed α _ h.dir_norm (dir_inner α ν) r

/-- The orthonormal frame `(γ̇,α×e)` of the tangent plane at `γ(r)`. -/
def basis (r : ℝ) : AngularBasis (h.arc r) :=
  have hm (i : Fin 2) : frameVec α ν r i ∈ planeAt (h.arc r) := by
    rw [planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right]
    fin_cases i
    exacts [(h.vec_relations r).1.1,(h.vec_relations r).1.2]
  have ho : Orthonormal ℝ fun i => (⟨frameVec α ν r i,hm i⟩ : planeAt (h.arc r)) := by
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · fin_cases i
      exacts [(h.vec_relations r).2.2,cross_norm (norm_eq_of_mem_sphere α) h.dir_norm
        (dir_inner α ν)]
    · fin_cases i <;> fin_cases j
      exacts [absurd rfl hij,(h.vec_relations r).2.1,
        (real_inner_comm _ _).trans (h.vec_relations r).2.1,absurd rfl hij]
  OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [planeAt_finrank]; rfl)).ge

theorem basis_apply (r : ℝ) (i : Fin 2) : (h.basis r i).val = frameVec α ν r i := by
  rw [basis,OrthonormalBasis.coe_mk]

/-- A fixed orthogonal change of the frame. -/
def frame (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    AngularBasis (h.arc r) := OrthonormalBasis.ofRepr ((h.basis r).repr.trans O)

theorem frame_apply (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (i : Fin 2) : h.frame O r i = ∑ j, O.symm (EuclideanSpace.single i 1) j • h.basis r j := by
  rw [OrthonormalBasis.sum_repr_symm,← OrthonormalBasis.repr_symm_single]
  rfl

theorem frame_refl (r : ℝ) : h.frame (.refl ℝ _) r = h.basis r := by
  rw [frame,LinearIsometryEquiv.trans_refl]

/-- The frame is parallel along the arc for the round connection. -/
theorem frame_parallel (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (i : Fin 2) : AlongMap.D round_riemannian.toSmoothMetric (1:ℝ)
      (fun s => (identifyPlane (h.arc s)).symm (h.frame O s i)) r = 0 := by
  obtain ⟨c,hc⟩ : ∃ c : EuclideanSpace ℝ (Fin 2), c = O.symm (EuclideanSpace.single i 1) := ⟨_,rfl⟩
  let e := arcDir α ν
  let n := cross α.val e
  let V : Space → Space := fun w =>
    c 0 • (⟪α.val,w⟫ • e - ⟪e,w⟫ • α.val) + c 1 • (n - ⟪n,w⟫ • w)
  have hV : ContDiff ℝ ∞ V := by
    change ContDiff ℝ ∞ fun w : Space => c 0 • (innerSL ℝ α.val w • e - innerSL ℝ e w • α.val) +
      c 1 • (n - innerSL ℝ n w • w)
    fun_prop
  have ht (w : Sphere) : ⟪w.val,V w.val⟫ = 0 := by
    simp only [V,inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,real_inner_comm w.val]
    ring
  have hve (s : ℝ) : V (h.arc s).val = c 0 • tangent α ν s + c 1 • n := by
    have h1 : ⟪α.val,(h.arc s).val⟫ = Real.cos s := by
      rw [arc_apply,inner_add_right,real_inner_smul_right,real_inner_smul_right,dir_inner,
        real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
      ring
    have h2 : ⟪e,(h.arc s).val⟫ = Real.sin s := by
      rw [arc_apply,inner_add_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_comm,dir_inner,real_inner_self_eq_norm_sq,h.dir_norm]
      ring
    have h3 : ⟪n,(h.arc s).val⟫ = 0 := by
      rw [real_inner_comm]
      exact (h.vec_relations s).1.2
    simp only [V,h1,h2,h3,tangent]
    module
  let Y := field fun w : Sphere => V w.val
  have hY : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% Y) :=
    field_smooth le_rfl (hV.contMDiff.comp contMDiff_coe_sphere)
  have he : (fun s => (identifyPlane (h.arc s)).symm (h.frame O s i)) = fun s => Y (h.arc s) := by
    funext s
    refine congrArg (identifyPlane (h.arc s)).symm (Subtype.ext ?_)
    rw [project_tangent (ht _),hve,frame_apply,← hc,Fin.sum_univ_two,Submodule.coe_add,
      Submodule.coe_smul,Submodule.coe_smul,basis_apply,basis_apply]
    rfl
  have hs : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) 1 h.arc :=
    Angular.sphere_curve_contMDiff (h.arc_smooth.of_le (by simp))
  rw [he,AlongMap.D_pullback _ (hs r) ((hY _).of_le (by simp)) 1]
  refine (identifyPlane (h.arc r)).injective ?_
  have hd : DifferentiableAt ℝ V (h.arc r).val := hV.differentiable (by simp) _
  rw [connection_ambient ((hY _).mdifferentiableAt (by simp)) hd
    (.of_forall fun w => (congrFun (cartesian_field ht) w).symm),map_zero]
  have hu : tangentIncl (h.arc r) (AlongMap.velocity ChartPlane h.arc 1 r) = tangent α ν r :=
    (Angular.tangentIncl_velocity hs r).trans (h.arc_deriv r).deriv
  have h1 := hd.hasFDerivAt.comp_hasDerivAt r (h.arc_deriv r)
  have h2 : V ∘ (fun s => (h.arc s).val) = fun s => c 0 • tangent α ν s + c 1 • n := funext hve
  rw [h2] at h1
  have h3 := h1.unique (((h.tangent_deriv r).const_smul (c 0)).add_const (c 1 • n))
  rw [hu,h3,smul_neg,← neg_smul,map_smul]
  refine smul_eq_zero_of_right _ (Subtype.ext ?_)
  rw [Initial.Coercivity.project_apply,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,
    one_smul,sub_self]
  rfl

/-- `st:fm093-1:short-arc`, the arc. It has unit speed, joins α to ν, and is the shorter of the two
arcs of its great circle. No piecewise C¹ curve from α to ν is shorter. -/
theorem short_arc :
    (0 < roundAngle α ν ∧ roundAngle α ν < π / 2) ∧
    (h.arc 0 = α ∧ h.arc (roundAngle α ν) = ν ∧ h.arc (2 * π) = α) ∧
    (∀ r, (h.arc r).val = Real.cos r • α.val + Real.sin r • arcDir α ν ∧
      ‖deriv (fun s => (h.arc s).val) r‖ = 1) ∧
    (roundLength h.arc 0 (roundAngle α ν) = roundAngle α ν ∧
      roundLength h.arc 0 (roundAngle α ν) < roundLength h.arc (roundAngle α ν) (2 * π)) ∧
    ∀ (c : ℝ → Sphere) (a b : ℝ), PiecewiseC1 c a b → c a = α → c b = ν →
      roundLength h.arc 0 (roundAngle α ν) ≤ roundLength c a b := by
  have h0 := h.angle
  refine ⟨h0,⟨h.arc_zero,h.arc_end,Subtype.ext (by simp [arc_apply])⟩,fun r => ⟨rfl,
    Angular.greatCircle_speed α _ h.dir_norm (dir_inner α ν) r⟩,⟨?_,?_⟩,fun c a b hc ha hb => ?_⟩
  · rw [arc_length,sub_zero]
  · rw [arc_length,arc_length]
    linarith [Real.pi_pos]
  · rw [arc_length,sub_zero,← ha,← hb]
    exact hc.minimality.2

/-- `st:fm093-1:short-arc`, the frame `(γ̇,α×e)` and its fixed orthogonal changes. They are
orthonormal bases of the tangent planes and parallel along the arc. -/
theorem short_frame (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ((h.basis r 0).val = deriv (fun s => (h.arc s).val) r ∧
      (h.basis r 1).val = cross α.val (arcDir α ν)) ∧
    h.frame (.refl ℝ _) r = h.basis r ∧
    ∀ i, h.frame O r i = ∑ j, O.symm (EuclideanSpace.single i 1) j • h.basis r j ∧
      AlongMap.D round_riemannian.toSmoothMetric (1:ℝ)
        (fun s => (identifyPlane (h.arc s)).symm (h.frame O s i)) r = 0 :=
  ⟨⟨(h.basis_apply r 0).trans (h.arc_deriv r).deriv.symm,h.basis_apply r 1⟩,h.frame_refl r,
    fun i => ⟨h.frame_apply O r i,h.frame_parallel O r i⟩⟩

/-- `st:fm093-1:short-arc`, the length and the chord of a subarc. -/
theorem short_subarc {r s : ℝ} (hr : r ∈ Icc 0 (roundAngle α ν)) (hs : s ∈ Icc 0 (roundAngle α ν)) :
    |roundLength h.arc r s| = |r - s| ∧
    |r - s| ≤ π / 2 * ‖(h.arc r).val - (h.arc s).val‖ ∧
    ‖(h.arc r).val - (h.arc s).val‖ ≤ ‖α.val - ν.val‖ := by
  have h0 := h.angle
  have h1 : |r - s| ≤ roundAngle α ν := abs_le.mpr ⟨by linarith [hr.1,hs.2],by linarith [hr.2,hs.1]⟩
  have h2 : |r - s| ≤ π := h1.trans (by linarith [Real.pi_pos])
  refine ⟨by rw [arc_length,abs_sub_comm],?_,?_⟩
  · have h3 := AngularCutoff.Chord.angle_le (h.arc r) (h.arc s)
    rwa [h.arc_angle h2,norm_sub_rev] at h3
  · rw [h.arc_chord h2,Angular.chord_eq]
    have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := |r - s| / 2) (y := roundAngle α ν / 2)
      (by linarith [abs_nonneg (r - s),Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith)
    linarith

/-- `st:fm093-1:short-arc`, the chord. Its points are not zero and their directions lie on the
arc. -/
theorem short_chord {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (1 - s) • ν.val + s • α.val ≠ 0 ∧ ∃ r ∈ Icc 0 (roundAngle α ν),
      (h.arc r).val = ‖(1 - s) • ν.val + s • α.val‖⁻¹ • ((1 - s) • ν.val + s • α.val) := by
  have h1 : ‖ν.val - α.val‖ < 2 := by
    rw [norm_sub_rev]
    linarith [h.le]
  have h2 : ‖α.val - ν.val‖ < 2 := by linarith [h.le]
  refine ⟨norm_pos_iff.mp (AngularCutoff.Arcs.segment_pos h2 s),?_⟩
  obtain ⟨r,hr,h3⟩ := AngularCutoff.Arcs.normalized_arc h1 (s := 1 - s)
    ⟨by linarith [hs.2],by linarith [hs.1]⟩ h.dir_norm (dir_inner α ν)
    (congrArg Subtype.val h.arc_end)
  refine ⟨r,hr,?_⟩
  rw [arc_apply,h3,AngularCutoff.Arcs.normalized,← AngularCutoff.Arcs.segment_swap]
  rfl

end ShortPair

end Curvature.Optical.Buffer
