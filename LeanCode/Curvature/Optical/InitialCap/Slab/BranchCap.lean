import Curvature.Optical.InitialCap.Slab.CapInput
import Curvature.Optical.InitialCap.Slab.GraphRecord
import Curvature.Optical.InitialCap.Evolution.Rows

/-!
# The cap of a branch and the fields of the initial slice

For Definition `st:fm115-2:assembly-input`. Let the initial metric, second form, lapse and phase
of a branch be those of a slice in one fixed direction. The level with label `z` is a section of
the seed, by the same axes, and the ten cap fields of the branch are the fields of the slice
restricted to that section. The phase of the branch is used as a family which is constant in the
angle, so that the vacuum identities at the initial boundary apply in one direction.
-/

open Filter MeasureTheory Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation Curvature.Optical.Slab
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Inversion (Seed)
open Angular (Sphere)
open Angular.Frequency (Sign)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat field)
open BoundaryOptics (Input slab spatial dx diff identity_atlas)
open Bootstrap (Branch CapFields)
open Tensor (oneFormEquiv)
open Sobolev (axis)
open Sharp (X)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-! ## Tensors along a section -/

namespace Section
variable {u : Seed} {w : Sphere} {v : ℝ} (S : Section u w v)

theorem covector_value (α : Ambient → Ambient →L[ℝ] ℝ) (y a : Sharp.X) :
    oneFormEquiv Sharp.X (S.covector α y) a = α (S.X y) (fderiv ℝ S.X y a) := by
  have h : ∀ F : Tensor Sharp.X 0 1, oneFormEquiv Sharp.X F a = PlaneEnergy.form F fun _ => a := by
    intro F
    change _ = Tensor.covariantEquiv Sharp.X 1 F fun _ => a
    rw [Tensor.covariant_apply _ Fin.elim0]
    induction F using Tensor.induction (Module.finBasis ℝ Sharp.X) with
    | zero => simp
    | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
    | smul t a ha => simp only [map_smul,LinearMap.smul_apply,ha]
    | elem u w => simp
  rw [h,covector,FixedFace.form_covector]
  rfl

theorem covector_eq {α : Ambient → Ambient →L[ℝ] ℝ} {y : Sharp.X} {F : Tensor Sharp.X 0 1}
    (h : ∀ a, oneFormEquiv Sharp.X F a = α (S.X y) (fderiv ℝ S.X y a)) : F = S.covector α y :=
  (oneFormEquiv Sharp.X).injective
    (LinearMap.ext fun a => (h a).trans (S.covector_value α y a).symm)

theorem bilinear_eq {T : Ambient → Chart.Form Ambient} {y : Sharp.X} {F : Tensor Sharp.X 0 2}
    (h : ∀ a b, Optical.bilinear F a b =
      T (S.X y) (fderiv ℝ S.X y a) (fderiv ℝ S.X y b)) : F = S.bilinear T y := by
  apply Optical.ext
  intro c
  rw [value_two,value_two,h,bilinear,FixedFace.bilinear,bilinear_ofBilinear]
  rfl

/-- The derivative along the section of a function on the slab at time zero. -/
theorem chain {s : ℝ} (hs : 0 ≤ s) {F : ℝ × Ambient → ℝ} (y a : Sharp.X)
    (hF : Coarea.ExtendsAt ∞ (slab s) (0,S.X y) F) :
    fderiv ℝ (fun y => F (0,S.X y)) y a = fderiv ℝ (fun x => F (0,x)) (S.X y) (fderiv ℝ S.X y a) ∧
      fderiv ℝ (fun x => F (0,x)) (S.X y) = dx s F (0,S.X y) := by
  have h := ClosedData.slice_fderiv (z := ((0,S.X y) : ℝ × Ambient)) (left_mem_Icc.mpr hs)
    ((hF.regular (ClosedData.mem (left_mem_Icc.mpr hs))).differentiableWithinAt (by simp))
  have hX := (S.X_smooth.differentiable (by simp) y).hasFDerivAt
  refine ⟨?_,h.fderiv⟩
  rw [h.fderiv]
  exact DFunLike.congr_fun (h.comp y hX).fderiv a

end Section

/-! ## The phase of a branch as a constant family -/

theorem constant_param {I : Set ℝ} {f : ℝ × Ambient → ℝ} (h : Slab.Smooth I f) :
    Slab.SmoothParam NormalData.Model I (fun q : ℝ × Ambient × Sphere => f (q.1,q.2.1)) := by
  have hs : Slab.SmoothParam Ambient I f := Slab.SmoothParam.of_charts fun t ht x =>
    ⟨.refl Ambient,identity_atlas,mem_univ _,h (t,x) ⟨ht,mem_univ _⟩⟩
  refine Slab.product_iff.mpr fun χ hχ ξ hξ t ht x hx y hy => ?_
  have hg : Slab.Germ I (Slab.coord χ f) (t,χ x) := hs χ hχ t ht x hx
  exact hg.precomp (a := fun z : ℝ × Ambient × Angular.ChartPlane => (z.1,z.2.1))
    (p := (t,χ x,ξ y)) isOpen_univ (mem_univ _)
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    fun _ hz => ⟨hz.1,mem_univ _⟩

variable {K₀ s : ℝ} {σ : Sign} {w₀ : Sphere}

/-- The phase `-U` of a branch as a family on its normal product, constant in the angle. -/
def branchPhase (B : Branch K₀ s σ w₀) : VacuumPhase s where
  pos := B.d.lt
  a := B.d.ambient
  vacuum := B.d.interior.vacuum
  positive := (B.d.capInput B.full).positive
  metric := B.d.riemannian
  smooth_n z hz := Coarea.ExtendsAt.germ_iff.mp ((B.d.capInput B.full).n_ext z hz)
  smooth_h z hz := Coarea.ExtendsAt.germ_iff.mp ((B.d.capInput B.full).h_ext z hz)
  u q := -B.d.U (q.1,q.2.1)
  smooth_u := constant_param (f := fun q => -B.d.U q) fun z hz =>
    Coarea.ExtendsAt.germ_iff.mp ((B.d.capInput B.full).u_ext z hz)
  eikonal z hz _ := (B.d.capInput B.full).eikonal z hz

theorem branchPhase_input (B : Branch K₀ s σ w₀) (w : Sphere) :
    (branchPhase B).input w = B.d.capInput B.full := rfl

/-- The differential along the section of the initial trace of the family. -/
theorem branch_trace (B : Branch K₀ s σ w₀) (w : Sphere) (g k : Field) (x : Ambient)
    (h : fderiv ℝ (fun x : Ambient => (B.d.capInput B.full).tau (0,x)) x =
      dx s (B.d.capInput B.full).tau (0,x)) :
    ((branchPhase B).arrays g k).dP w x (((branchPhase B).arrays g k).tau w) =
      (dx s (B.d.capInput B.full).tau (0,x)).comp ((B.d.capInput B.full).proj (0,x)) := by
  have h₁ : ((branchPhase B).arrays g k).tau w = fun x => (B.d.capInput B.full).tau (0,x) := by
    rw [← branchPhase_input B w]
    rfl
  have h₂ : ((branchPhase B).arrays g k).proj w x = (B.d.capInput B.full).proj (0,x) := by
    rw [← branchPhase_input B w]
    rfl
  rw [Arrays.dP,h₁,h₂,h]

section Fields
variable (B : Branch K₀ s σ w₀) {u : Seed} {w : Sphere} {v z : ℝ} (S : Section u w v)
  (hS : ∀ y, S.X y = B.x (0,z,y)) (g k : Field)

include hS

theorem branch_tangent (y a : X) :
    ((B.geometry z).Z (0,y) a : Ambient) = fderiv ℝ S.X y a := by
  have hX : S.X = fun y => B.x (0,z,y) := funext hS
  rw [hX]
  change mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Ambient) (fun y => B.x (0,z,y)) y a = _
  rw [mfderiv_eq_fderiv]
  rfl

theorem branch_point (y : X) : (B.geometry z).Φ (0,y) = ((0:ℝ),S.X y) :=
  Prod.ext rfl (hS y).symm

omit hS in
include B in
theorem branch_mem (x : Ambient) : ((0,x) : ℝ × Ambient) ∈ slab s :=
  ClosedData.mem (left_mem_Icc.mpr B.d.lt.le)

omit hS in
include B in
theorem face_mem (y : X) : ((0,y) : ℝ × X) ∈ ClosedData.cylinder 0 s X :=
  ClosedData.mem (left_mem_Icc.mpr B.d.lt.le)

theorem branch_proj (y a : X) : (B.d.capInput B.full).proj (0,S.X y) (fderiv ℝ S.X y a) =
    fderiv ℝ S.X y a := by
  have h := (B.geometry z).proj_cap B.full (face_mem B y) a
  have hΦ : (B.geometry z).Φ (0,y) = ((0:ℝ),S.X y) := branch_point B S hS y
  have hZ : ((B.geometry z).Z (0,y) a : Ambient) = fderiv ℝ S.X y a := branch_tangent B S hS y a
  rw [hΦ,hZ] at h
  exact h

theorem branch_second (y : X) (e : Ambient) (a : X) :
    (B.geometry z).d.k ((B.geometry z).Φ (0,y)) e ((B.geometry z).Z (0,y) a) =
      (B.d.capInput B.full).k (0,S.X y) e
        ((B.d.capInput B.full).proj (0,S.X y) (fderiv ℝ S.X y a)) := by
  refine (B.d.k_cartesian B.full _ _ _).trans ?_
  have hΦ : (B.geometry z).Φ (0,y) = ((0:ℝ),S.X y) := branch_point B S hS y
  have hZ : ((B.geometry z).Z (0,y) a : Ambient) = fderiv ℝ S.X y a := branch_tangent B S hS y a
  rw [branch_proj B S hS]
  change (B.d.capInput B.full).k ((B.geometry z).Φ (0,y)) e
    ((B.geometry z).Z (0,y) a : Ambient) = _
  rw [hΦ,hZ]

theorem branch_kappa (y a : X) : oneFormEquiv X ((B.geometry z).kappa (0,y)) a =
    (((B.d.capInput B.full).k (0,S.X y) ((B.d.capInput B.full).N (0,S.X y))).comp
      ((B.d.capInput B.full).proj (0,S.X y))) (fderiv ℝ S.X y a) := by
  have h : oneFormEquiv X ((B.geometry z).kappa (0,y)) a =
      B.d.k ((B.geometry z).Φ (0,y)) (B.d.spaceNormal ((B.geometry z).Φ (0,y)))
        ((B.geometry z).Z (0,y) a) := by
    change oneFormEquiv X ((oneFormEquiv X).symm _) a = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hN : B.d.spaceNormal ((B.geometry z).Φ (0,y)) =
      (B.d.capInput B.full).N (0,S.X y) := by
    rw [branch_point B S hS]
    exact (B.d.capInput_N B.full (branch_mem B (S.X y))).symm
  rw [h,hN]
  exact branch_second B S hS y _ a

/-- The tangential differential of a function on the slab along the section. -/
theorem branch_scalar {F : ℝ × Ambient → ℝ} {f : ℝ × X → ℝ} (y a : X)
    (hF : Coarea.ExtendsAt ∞ (slab s) (0,S.X y) F) (hf : ∀ y, f (0,y) = F (0,S.X y)) :
    oneFormEquiv X (Hodge.Geometry.dP f (0,y)) a =
      ((dx s F (0,S.X y)).comp ((B.d.capInput B.full).proj (0,S.X y))) (fderiv ℝ S.X y a) := by
  have h : oneFormEquiv X (Hodge.Geometry.dP f (0,y)) a = fderiv ℝ (fun y => f (0,y)) y a := by
    change oneFormEquiv X ((oneFormEquiv X).symm _) a = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨h₁,h₂⟩ := S.chain B.d.lt.le y a hF
  rw [h,funext hf,h₁,h₂,ContinuousLinearMap.comp_apply,branch_proj B S hS]

theorem branch_logs (y a : X) :
    oneFormEquiv X (Hodge.Geometry.dP (Real.log ∘ (B.geometry z).b) (0,y)) a =
      (branchPhase B).sectionD w (S.X y) (Real.log ∘ (B.d.capInput B.full).b)
        (fderiv ℝ S.X y a) ∧
    oneFormEquiv X (Hodge.Geometry.dP (Real.log ∘ (B.geometry z).n) (0,y)) a =
      (branchPhase B).sectionD w (S.X y) (Real.log ∘ B.d.ambient.n) (fderiv ℝ S.X y a) := by
  have hp := branch_mem B (S.X y)
  have hr := B.d.capInput_regular B.full hp
  constructor
  · refine branch_scalar B S hS y a (((B.d.capInput B.full).b_ext hp hr).log hp
      (inv_pos.mpr ((B.d.capInput B.full).Tu_pos hp hr))) fun y => congrArg Real.log ?_
    change B.d.b ((B.geometry z).Φ (0,y)) = _
    rw [branch_point B S hS]
    exact (B.d.capInput_b B.full (branch_mem B _)).symm
  · refine branch_scalar B S hS y a (((B.d.capInput B.full).n_ext _ hp).log hp
      ((B.d.capInput B.full).positive _ hp)) fun y => congrArg Real.log ?_
    change B.d.ambient.n ((B.geometry z).Φ (0,y)) = _
    rw [branch_point B S hS]

theorem branch_forms (y : X) :
    (B.geometry z).χ (0,y) = S.bilinear (((branchPhase B).arrays g k).chi w) y ∧
    (B.geometry z).kP (0,y) = S.bilinear (((branchPhase B).arrays g k).kP w) y := by
  have hΦ : (B.geometry z).Φ (0,y) = ((0:ℝ),S.X y) := branch_point B S hS y
  have hZ (a : X) : ((B.geometry z).Z (0,y) a : Ambient) = fderiv ℝ S.X y a :=
    branch_tangent B S hS y a
  constructor
  · refine S.bilinear_eq fun a b => ?_
    refine ((B.geometry z).chi_cap B.full (face_mem B y) a b).trans ?_
    rw [hΦ,hZ,hZ]
    rfl
  · refine S.bilinear_eq fun a b => ?_
    change Optical.bilinear (Tensor.ofBilinear _) a b = _
    rw [bilinear_ofBilinear]
    refine (branch_second B S hS y ((B.geometry z).Z (0,y) a) b).trans ?_
    rw [hZ]
    change _ = (B.d.capInput B.full).k (0,S.X y)
      ((B.d.capInput B.full).proj (0,S.X y) (fderiv ℝ S.X y a))
      ((B.d.capInput B.full).proj (0,S.X y) (fderiv ℝ S.X y b))
    rw [branch_proj B S hS y a]

theorem branch_trace_row (y : X) :
    (B.geometry z).w (0,y) = S.covector (fun x => ((branchPhase B).arrays g k).dP w x
      (((branchPhase B).arrays g k).tau w)) y := by
  have hp := branch_mem B (S.X y)
  have ht := (B.d.capInput B.full).tau_ext hp (B.d.capInput_regular B.full hp)
  refine S.covector_eq fun a => ?_
  rw [branch_trace B w g k (S.X y) (S.chain B.d.lt.le y 0 ht).2]
  refine branch_scalar B S hS (f := (B.geometry z).τ) y a ht fun y => ?_
  rw [← branch_point B S hS]
  exact (B.geometry z).tau_cap B.full (face_mem B y)

/-- The cap fields of a branch are the physical fields of its product at time zero, restricted
to the section which describes the same level with the same labels. -/
theorem branch_fields : B.cap z = S.capFields ((branchPhase B).arrays g k) := by
  rw [CapFields.mk.injEq]
  refine ⟨funext fun y => (branch_forms B S hS g k y).1,
    funext fun y => (branch_forms B S hS g k y).2,
    funext fun y => S.covector_eq fun a => branch_kappa B S hS y a,?_,?_,?_,
    funext fun y => S.covector_eq fun a => (branch_logs B S hS y a).1,?_,
    funext fun y => branch_trace_row B S hS g k y,?_⟩ <;> refine funext fun y => ?_
  · refine S.covector_eq fun a => ?_
    change oneFormEquiv X ((B.geometry z).kappa (0,y) -
      Hodge.Geometry.dP (Real.log ∘ (B.geometry z).n) (0,y)) a = _
    rw [map_sub,LinearMap.sub_apply,branch_kappa B S hS,(branch_logs B S hS (w := w) y a).2]
    rfl
  · refine S.covector_eq fun a => ?_
    change oneFormEquiv X ((B.geometry z).kappa (0,y) +
      Hodge.Geometry.dP (Real.log ∘ (B.geometry z).b) (0,y)) a = _
    rw [map_add,LinearMap.add_apply,branch_kappa B S hS,(branch_logs B S hS (w := w) y a).1]
    rfl
  · change B.d.defect ((B.geometry z).Φ (0,y)) = _
    rw [branch_point B S hS]
    exact (B.d.defect_cartesian B.full (branch_mem B _)).1
  · change B.d.ambient.n ((B.geometry z).Φ (0,y)) = _
    rw [branch_point B S hS]
    rfl
  · refine (B.mass_cap z (face_mem B y)).trans ?_
    rw [branch_point B S hS]
    rfl

end Fields

/-! ## Identification with a slice -/

/-- The slice with the phase in one fixed direction. -/
def Slice.fixed (C : Slice) (w : Sphere) : Slice where
  g := C.g
  k := C.k
  h := C.h
  l := C.l
  u p := C.u (p.1,w)
  n := C.n
  metric := C.metric
  second := C.second
  symmetric := C.symmetric
  auxiliary := C.auxiliary
  auxiliary_second := C.auxiliary_second
  seed := C.seed.comp (contMDiff_fst.prodMk contMDiff_const)
  lapse := C.lapse
  positive := C.positive

/-- The initial metric, second form, lapse and signed phase of the branch are those of the slice
in the direction `w`. -/
structure BranchStart (B : Branch K₀ s σ w₀) (C : Slice) (w : Sphere) : Prop where
  metric : ∀ x, spatial B.d.ambient (0,x) = field C.g x
  second : ∀ x, (B.d.capInput B.full).k (0,x) = field C.k x
  lapse : ∀ x, B.d.ambient.n (0,x) = C.n x
  phase : ∀ x, B.d.U (0,x) = -C.u (x,w)

namespace BranchStart
variable {B : Branch K₀ s σ w₀} {C : Slice} {w : Sphere} (H : BranchStart B C w)
include H

theorem regular (x : Ambient) : Dx C.u w x ≠ 0 := by
  have hz := (branchPhase B).mem_zero x
  have hr := B.d.capInput_regular B.full hz
  have h := (branchPhase B).dx_zero x ((B.d.capInput B.full).u_ext _ hz)
  have hu : (fun y => (B.d.capInput B.full).u (0,y)) = fun y => C.u (y,w) :=
    funext fun y => (congrArg Neg.neg (H.phase y)).trans (neg_neg _)
  rw [hu] at h
  exact fun h₀ => hr (h.trans h₀)

theorem arrays : (branchPhase B).arrays C.g C.k = (C.fixed w).arrays :=
  VacuumPhase.arrays_eq (C := C.fixed w) H.metric
    (fun x _ => (congrArg Neg.neg (H.phase x)).trans (neg_neg _)) (fun _ x => H.regular x)
    (fun _ x => H.second x) H.lapse

variable {v z : ℝ} (S : Section C.u w v) (hS : ∀ y, S.X y = B.x (0,z,y))
include hS

/-- The cap fields of the branch are the fields of the slice along the section. -/
theorem cap : B.cap z = S.capFields C.arrays := by
  rw [branch_fields B S hS C.g C.k,H.arrays]
  rfl

/-- The initial leaf metric of the branch is the induced metric of the section. -/
theorem plane (y : X) : (B.P₀ z).matrix y = S.gamma C.g y := by
  refine Matrix.ext fun i j => ?_
  rw [S.gamma_apply]
  have h (a b : X) : (B.geometry z).γ (0,y) a b =
      spatial B.d.ambient ((B.geometry z).Φ (0,y)) ((B.geometry z).Z (0,y) a : Ambient)
        ((B.geometry z).Z (0,y) b : Ambient) := rfl
  refine (h _ _).trans ?_
  rw [branch_point B S hS,branch_tangent B S hS,branch_tangent B S hS,H.metric]
  rfl

end BranchStart

/-! ## The section of a level -/

/-- Three orthonormal columns. -/
theorem exists_columns (a : Fin 3 → Ambient) (h : ∀ i j, ⟪a i,a j⟫ = if i = j then 1 else 0) :
    ∃ Q : Mat 3, Qᵀ * Q = 1 ∧ ∀ j, euclideanOperator Q (axis j) = a j := by
  refine ⟨Matrix.of fun i j => a j i,?_,fun j => ?_⟩
  · refine Matrix.ext fun i j => ?_
    have hh := h j i
    rw [PiLp.inner_apply] at hh
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.transpose_apply,Matrix.of_apply]
    simpa only [RCLike.inner_apply,conj_trivial,eq_comm (a := j)] using hh
  · rw [euclideanOperator_apply]
    ext i
    simp [axis,Matrix.mulVec_single,Matrix.col]

theorem BranchStart.orthogonal {w : Sphere} (B : Branch K₀ s σ w₀)
    (hw : w.val = w₀.val ∨ w.val = -w₀.val) (i : Fin 2) : ⟪B.axes.a i,w.val⟫ = 0 := by
  rcases hw with h | h
  · rw [h]
    exact B.axes.normal i
  · rw [h,inner_neg_right,B.axes.normal i,neg_zero]

/-- The point of a level with a given projection onto the axes is unique. Hence a section with the
axes of the branch describes the level with the same labels. -/
theorem BranchStart.section_eq {B : Branch K₀ s σ w₀} {C : Slice} {w : Sphere}
    (H : BranchStart B C w) (hw : w.val = w₀.val ∨ w.val = -w₀.val) {z : ℝ}
    (S : Section C.u w (-z)) (he : ∀ i, S.e i = B.axes.a i) (y : X) :
    S.X y = B.x (0,z,y) := by
  have hz : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr B.time.1.le
  obtain ⟨r,hr⟩ := (B.slice_bijective hz).2 (S.X y)
  change B.x (0,r) = S.X y at hr
  have hr₁ : r.1 = z := by
    rw [← B.phase 0 hz r,hr,H.phase,S.X_level,neg_neg]
  have hr₂ : r.2 = y := by
    ext i
    rw [← B.graph r.1 r.2 i]
    change ⟪B.x (0,r),B.axes.a i⟫ = _
    rw [hr,S.X_apply,inner_add_left,sum_inner,real_inner_smul_left,real_inner_comm,
      orthogonal B hw,mul_zero,add_zero]
    simp only [he,real_inner_smul_left,B.axes.ortho,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← hr,← hr₁,← hr₂]

theorem BranchStart.exists_section {B : Branch K₀ s σ w₀} {C : Slice} {w : Sphere}
    (H : BranchStart B C w) (hw : w.val = w₀.val ∨ w.val = -w₀.val)
    (hl : ∀ (v : ℝ) (Q : Mat 3), Qᵀ * Q = 1 → euclideanOperator Q (axis 2) = w.val →
      ∃ S : Section C.u w v, S.Q = Q) (z : ℝ) :
    ∃ S : Section C.u w (-z), (∀ i, S.e i = B.axes.a i) ∧ ∀ y, S.X y = B.x (0,z,y) := by
  have hn := orthogonal B hw
  have h₁ : ⟪w.val,w.val⟫ = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp w.property,one_pow]
  obtain ⟨Q,hQ,hc⟩ := exists_columns ![B.axes.a 0,B.axes.a 1,w.val] (by
    intro i j
    fin_cases i <;> fin_cases j
    · exact B.axes.ortho 0 0
    · exact B.axes.ortho 0 1
    · exact hn 0
    · exact B.axes.ortho 1 0
    · exact B.axes.ortho 1 1
    · exact hn 1
    · exact (real_inner_comm _ _).trans (hn 0)
    · exact (real_inner_comm _ _).trans (hn 1)
    · exact h₁)
  obtain ⟨S,rfl⟩ := hl (-z) Q hQ (hc 2)
  have he (i : Fin 2) : S.e i = B.axes.a i := by
    have hb : S.e i = euclideanOperator S.Q (axis (Fin.castSucc i)) := by
      change euclideanOperator S.Q (Parabolic.Graph.point (axis i) 0) = _
      refine congrArg _ ?_
      ext j
      fin_cases i <;> fin_cases j <;> simp [Parabolic.Graph.point,axis,Fin.snoc]
    rw [hb,hc]
    fin_cases i <;> rfl
  exact ⟨S,he,H.section_eq hw S he⟩

/-- The three cap rows of the branch at the size of the expansion. -/
theorem BranchStart.rows {B : Branch K₀ s σ w₀} {C : Slice} {w : Sphere}
    (H : BranchStart B C w) (hw : w.val = w₀.val ∨ w.val = -w₀.val) {p : Heat.Profiles}
    {A η : ℝ} (hE : Expansion C.arrays C.u p A η) (hη : 0 ≤ η) (h₂ : 2 ≤ K₀) (hA : A ≤ K₀)
    (z : ℝ) : CapFields.Bounds (B.P₀ z) (B.cap z) p η := by
  obtain ⟨S,-,hS⟩ := H.exists_section hw (fun v Q => hE.level w v Q) z
  rw [H.cap S hS]
  exact hE.rows hη h₂ hA S (B.P₀ z) (H.plane S hS)

end Curvature.Optical.InitialCap
