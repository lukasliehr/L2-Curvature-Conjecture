import Curvature.Optical.Buffer.Angular.Fields
import Curvature.Optical.Buffer.Original

/-!
# The columns of the augmented normal and their angular defect

Step 1 of `st:fd115-1:normal-derivatives`. For constant z one has `J_ωz = W[P_ωz]+(ω·z)N`, and the
angular derivative of the argument `P_ωz` cancels the term `(ω·z)W[e]` of the radial summand, so
`(d_ωJ[e])z = R(e,P_ωz)` with `R = ∇^σW+σN`. The sum of a bilinear map over the projections of the
Cartesian basis is its trace on the plane. Hence `|J|² = 1+tr_σG ≤ 5` and `|d_ωJ| = |R| ≤ |C|+|H|`.
-/

open Filter Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form)
open Dispersive (angularD angularD_comp)
open Initial.CapArea (project)
open Initial.Coercivity (project_apply radial radial_unit)

set_option synthInstance.maxSize 2048

namespace PhaseSlab

section Cone

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sphere → F} {θ : Sphere}

/-- The homogeneous extension of degree zero has no radial derivative. -/
theorem radial_zero (f : Sphere → F) (q : Space) :
    fderiv ℝ (f ∘ radial) q q = 0 := by
  by_cases h : DifferentiableAt ℝ (f ∘ radial) q
  · have hl : HasDerivAt (fun s : ℝ => (1+s) • q) q 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).smul_const q
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (1+s) • q) (0:ℝ)
      (by simpa using h.hasFDerivAt) hl
    refine h2.unique ((hasDerivAt_const (0:ℝ) (f (radial q))).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with s hs
    exact congrArg f (radial_scale (by linarith) q)
  · rw [fderiv_zero_of_not_differentiableAt h,_root_.zero_apply]

theorem plane_orthogonal (e : planeAt θ) : ⟪θ.val,e.val⟫ = (0:ℝ) :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp ((Angular.planeAt_eq θ).le e.property)

theorem project_split (θ : Sphere) (z : Space) :
    z = (project θ z : Space) + ⟪θ.val,z⟫ • θ.val := by
  rw [project_apply]
  abel

theorem radial_project (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f θ) (z : Space) :
    fderiv ℝ (f ∘ radial) θ.val z = angularD f θ (project θ z) := by
  conv_lhs => rw [project_split θ z,map_add,map_smul,
    radial_zero,smul_zero,add_zero]
  exact (angularD_radial hf _).symm

/-- The angular derivative of `ω ↦ d_ωf[P_ωz]+(ω·z)f(ω)` in the direction e is
`(∇^σd_ωf+σf)(e,P_ωz)`. -/
theorem cone_turn (hf : ContMDiff (𝓡 2) 𝓘(ℝ,F) ∞ f) (z : Space) (e : planeAt θ) :
    angularD (fun ν => angularD f ν (project ν z) + ⟪ν.val,z⟫ • f ν) θ e =
      roundH f θ e (project θ z) + ⟪e.val,(project θ z).val⟫ • f θ := by
  let G : Space → F := f ∘ radial
  have hG : ContDiffAt ℝ ∞ G θ.val := Initial.AngularChain.extension (hf θ)
  have hG₁ : HasFDerivAt G (fderiv ℝ G θ.val) θ.val := (hG.differentiableAt (by simp)).hasFDerivAt
  have hG₂ : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) θ.val) θ.val :=
    ((hG.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have hv : G θ.val = f θ := congrArg f (radial_unit θ)
  let g : Space → F := fun q => fderiv ℝ G q z + ⟪q,z⟫ • G q
  have hg : (fun ν : Sphere => angularD f ν (project ν z) + ⟪ν.val,z⟫ • f ν) =
      g ∘ fun ν : Sphere => ν.val := funext fun ν => by
    change _ = fderiv ℝ (f ∘ radial) ν.val z + ⟪ν.val,z⟫ • f (radial ν.val)
    rw [radial_project (hf ν),radial_unit]
  have hi : HasFDerivAt (fun q : Space => ⟪q,z⟫) (innerSL ℝ z) θ.val :=
    ((innerSL ℝ z).hasFDerivAt (x := θ.val)).congr_of_eventuallyEq
      (.of_forall fun q => real_inner_comm _ _)
  have hd : HasFDerivAt g _ θ.val :=
    (hG₂.clm_apply (hasFDerivAt_const z θ.val)).add (hi.smul hG₁)
  -- the radial derivative of the first differential
  have hr : fderiv ℝ (fderiv ℝ G) θ.val e.val θ.val = -fderiv ℝ G θ.val e.val := by
    have h₁ := hG₂.clm_apply (hasFDerivAt_id θ.val)
    have h₃ := DFunLike.congr_fun (h₁.unique ((hasFDerivAt_const (0:F) θ.val).congr_of_eventuallyEq
      (.of_forall fun q => radial_zero f q))) e.val
    have h₄ : fderiv ℝ G θ.val e.val + fderiv ℝ (fderiv ℝ G) θ.val e.val θ.val = 0 := by
      simpa using h₃
    exact eq_neg_of_add_eq_zero_right h₄
  have he : ⟪z,e.val⟫ = ⟪e.val,(project θ z).val⟫ := by
    conv_lhs => rw [project_split θ z,inner_add_left,real_inner_smul_left,plane_orthogonal,
      mul_zero,add_zero]
    exact real_inner_comm _ _
  rw [hg,angularD_comp (A := g) (f := fun ν : Sphere => ν.val) hd.differentiableAt
    ((position_smooth θ).mdifferentiableAt (by simp)),angularD_position,hd.fderiv]
  have hs : fderiv ℝ (fderiv ℝ G) θ.val e.val z = roundH f θ e (project θ z) -
      ⟪θ.val,z⟫ • fderiv ℝ G θ.val e.val := by
    have h₁ : roundH f θ e (project θ z) =
        fderiv ℝ (fderiv ℝ G) θ.val e.val (project θ z).val := by
      change fderiv ℝ (fderiv ℝ G) θ.val e.val (project θ z).val -
        fderiv ℝ G θ.val (⟪e.val,(project θ z).val⟫ • θ.val) = _
      rw [map_smul]
      change _ - _ • fderiv ℝ (f ∘ radial) θ.val θ.val = _
      rw [radial_zero,smul_zero,sub_zero]
    rw [h₁]
    conv_lhs => rw [project_split θ z,map_add,map_smul,hr]
    rw [smul_neg,← sub_eq_add_neg]
  have ht : ((fderiv ℝ G θ.val).comp (0 : Space →L[ℝ] Space) +
      (fderiv ℝ (fderiv ℝ G) θ.val).flip z + (⟪θ.val,z⟫ • fderiv ℝ G θ.val +
        (innerSL ℝ z).smulRight (G θ.val))) e.val = fderiv ℝ (fderiv ℝ G) θ.val e.val z +
          (⟪θ.val,z⟫ • fderiv ℝ G θ.val e.val + ⟪z,e.val⟫ • G θ.val) := by
    simp
  refine ht.trans ?_
  rw [hs,he,hv]
  abel

/-- The trace over the projections of the Cartesian basis is the trace on the plane. -/
theorem project_trace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : planeAt θ →L[ℝ] planeAt θ →L[ℝ] V) :
    ∑ k : Fin 3, Q (project θ (EuclideanSpace.single k 1)) (project θ (EuclideanSpace.single k 1)) =
      ∑ a, Q (planeBasis θ a) (planeBasis θ a) := by
  have hp (k : Fin 3) : project θ (EuclideanSpace.single k 1) =
      ∑ a, (planeBasis θ a).val k • planeBasis θ a := by
    rw [← (planeBasis θ).sum_repr' (project θ (EuclideanSpace.single k 1))]
    refine Finset.sum_congr rfl fun a _ => congrArg (· • planeBasis θ a) ?_
    change ⟪(planeBasis θ a).val,(project θ (EuclideanSpace.single k 1)).val⟫ = _
    rw [project_apply,inner_sub_right,real_inner_smul_right,
      real_inner_comm (θ.val) (planeBasis θ a).val,plane_orthogonal,mul_zero,sub_zero,
      EuclideanSpace.inner_single_right]
    simp
  have ho (a c : Fin 2) : ∑ k, (planeBasis θ a).val k * (planeBasis θ c).val k =
      if a = c then (1:ℝ) else 0 := by
    have h := (planeBasis θ).inner_eq_ite a c
    rw [Submodule.coe_inner,PiLp.inner_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm ((planeBasis θ a).val k) _
  simp only [hp,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  calc _ = ∑ c, (∑ k, (planeBasis θ a).val k * (planeBasis θ c).val k) •
        Q (planeBasis θ c) (planeBasis θ a) := by
        exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_smul]
    _ = _ := by simp [ho]

end Cone

variable {J : Time.Domain} {D : NormalSlab J Space Space}
    (P : PositivePhase D Angular.ChartPlane (univ : Set Sphere)) {p : ℝ × Space} {θ : Sphere}

/-- `(d_ωJ[e])z = R(e,P_ωz)` for constant z. -/
theorem normalJ_turn (hp : p.1 ∈ J.carrier) (z : Space) (e : planeAt θ) :
    angularD (fun ν => normalJ P p ν z) θ e = normalR P p θ e (project θ z) :=
  cone_turn (f := fun ν => normal P p ν) (fun ν => normal_smooth P hp (mem_univ ν)) z e

end PhaseSlab

namespace Buffer.BufferSlab

open PhaseSlab (length₂ length₂_sq normalC normalE normalR normalJ_turn planeBasis project_trace)

variable {S Λ : ℝ} (B : BufferSlab S Λ) {θ : Sphere} {p : ℝ × Space}

/-- `|J_ω|² = 1+tr_σG_ω`. -/
theorem lengthJ_sq (hp : p.1 ∈ Icc 0 S) :
    B.lengthJ θ p ^ 2 = 1 + ∑ a, B.G p θ (planeBasis θ a) (planeBasis θ a) := by
  have h₁ : B.slab.slice p (B.N p θ) (B.N p θ) = 1 := PhaseSlab.normal_unit B.phase hp (mem_univ θ)
  have h₀ (v : planeAt θ) : B.slab.slice p (B.dN p θ v) (B.N p θ) = 0 :=
    PhaseSlab.normalD_normal B.phase hp v
  have h₀' (v : planeAt θ) : B.slab.slice p (B.N p θ) (B.dN p θ v) = 0 :=
    ((B.slab.riemannian p.1 hp).symm p.2 _ _).trans (h₀ v)
  have hk (k : Fin 3) : B.slab.slice p (B.normalColumn θ k p) (B.normalColumn θ k p) =
      B.G p θ (project θ (EuclideanSpace.single k 1)) (project θ (EuclideanSpace.single k 1)) +
        θ.val k * θ.val k := by
    rw [B.normalColumn_apply]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,h₀,h₀',h₁,smul_eq_mul,
      B.G_apply,EuclideanSpace.inner_single_right]
    simp
  have hs : ∑ k, θ.val k * θ.val k = 1 := by
    have h := real_inner_self_eq_norm_sq θ.val
    rw [norm_eq_of_mem_sphere,one_pow,PiLp.inner_apply] at h
    exact h
  rw [lengthJ,B.arrayLength_sq hp]
  simp only [hk,Finset.sum_add_distrib,hs,project_trace (B.G p θ)]
  exact add_comm _ _

theorem lengthJ_le (h : B.Charts 2) (hp : p.1 ∈ Icc 0 S) : B.lengthJ θ p ≤ √5 := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [B.lengthJ_sq hp,Fin.sum_univ_two]
  have hu (a : Fin 2) : B.G p θ (planeBasis θ a) (planeBasis θ a) ≤ 2 := by
    have h₁ := h.G_upper p.1 hp p.2 θ (planeBasis θ a)
    rwa [(planeBasis θ).orthonormal.1 a,one_pow,mul_one] at h₁
  linarith [hu 0,hu 1]

/-- `|d_ωJ|` is the length of `R = ∇^σW+σN`. -/
theorem turnJ_eq (hp : p.1 ∈ Icc 0 S) :
    B.turnJ θ p = length₂ (B.slab.slice p) (normalR B.phase p θ) := by
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hk (k : Fin 3) : angularD (fun ν => B.normalColumn ν k p) θ (planeBasis θ a) =
      normalR B.phase p θ (planeBasis θ a) (project θ (EuclideanSpace.single k 1)) :=
    normalJ_turn B.phase hp _ _
  simp only [hk]
  exact project_trace ((B.slab.slice p).bilinearComp (normalR B.phase p θ (planeBasis θ a))
    (normalR B.phase p θ (planeBasis θ a)))

/-- `|d_ωJ| ≤ |C_G|+|H_G|`. -/
theorem turnJ_le (hp : p.1 ∈ Icc 0 S) : B.turnJ θ p ≤
    length₂ (B.slab.slice p) (normalC B.phase p θ) +
      length₂ (ContinuousLinearMap.mul ℝ ℝ) (normalE B.phase p θ) := by
  have h₁ : 0 ≤ length₂ (B.slab.slice p) (normalC B.phase p θ) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ length₂ (ContinuousLinearMap.mul ℝ ℝ) (normalE B.phase p θ) := Real.sqrt_nonneg _
  rw [B.turnJ_eq hp]
  refine le_of_sq_le_sq ?_ (add_nonneg h₁ h₂)
  rw [PhaseSlab.normalR_length B.phase hp]
  nlinarith [mul_nonneg h₁ h₂]

/-- `|H_G| ≤ 2‖H_G‖` for the operator norm of the Gram defect. -/
theorem gramLength_le (p : ℝ × Space) (θ : Sphere) :
    length₂ (ContinuousLinearMap.mul ℝ ℝ) (normalE B.phase p θ) ≤ 2 * B.gramDefect p θ := by
  have h₀ := B.gramDefect_nonneg p θ
  have he (a c : Fin 2) : normalE B.phase p θ (planeBasis θ a) (planeBasis θ c) *
      normalE B.phase p θ (planeBasis θ a) (planeBasis θ c) ≤ B.gramDefect p θ ^ 2 := by
    have h := B.gramDefect_apply p θ (planeBasis θ a) (planeBasis θ c)
    rw [(planeBasis θ).orthonormal.1 a,(planeBasis θ).orthonormal.1 c,mul_one,mul_one] at h
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  simp only [Fin.sum_univ_two,ContinuousLinearMap.mul_apply']
  nlinarith [he 0 0,he 0 1,he 1 0,he 1 1]

end Buffer.BufferSlab
end Curvature.Optical
