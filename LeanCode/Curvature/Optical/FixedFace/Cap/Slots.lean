import Curvature.Optical.FixedFace.Cap.Bundle
import Curvature.Optical.FixedFace.Projections.Along

/-!
# Tensor bundles of moving orthonormal frames

Definition `st:fd109-1:cap-spaces`, the induced bundles. A metric vector bundle over the plane with
a metric connection has skew connection coefficients in a smooth orthonormal frame. A covariant
tensor bundle has one such matrix for each slot, which may come from different vector bundles. The
covariant derivative of the components consists of the components of the covariant derivative, for
covariant tensors of all ranks and for linear maps between two of the vector bundles.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.FixedFace

open Chart (Form)
open Heat.Plane (Comparable X)
open Projection (Coefficients mapDeriv ten ten_rule vec)

variable {K : ℝ} {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ}

/-! ## The coefficients of a tensor product connection -/

namespace Slot

/-- The elementary map in slot k, which puts j into this slot of the words with letter i. -/
def unit (k : Fin r) (i j : κ) :
    EuclideanSpace ℝ (Fin r → κ) →L[ℝ] EuclideanSpace ℝ (Fin r → κ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun I => if I k = i then v (update I k j) else 0
      map_add' := fun v w => PiLp.ext fun I => by
        by_cases h : I k = i <;> simp [h]
      map_smul' := fun c v => PiLp.ext fun I => by
        by_cases h : I k = i <;> simp [h] }

theorem unit_apply (k : Fin r) (i j : κ) (v : EuclideanSpace ℝ (Fin r → κ)) (I : Fin r → κ) :
    unit k i j v I = if I k = i then v (update I k j) else 0 := rfl

/-- The derivative term `-∑_k ∑_j A_k(I_k,j) v_{I[k→j]}` of matrices `A_k` in the slots. -/
def action (A : Fin r → κ → κ → ℝ) :
    EuclideanSpace ℝ (Fin r → κ) →L[ℝ] EuclideanSpace ℝ (Fin r → κ) :=
  -∑ k, ∑ i, ∑ j, A k i j • unit k i j

theorem action_apply (A : Fin r → κ → κ → ℝ) (v : EuclideanSpace ℝ (Fin r → κ))
    (I : Fin r → κ) : action A v I = -∑ k, ∑ j, A k (I k) j * v (update I k j) := by
  let L : EuclideanSpace ℝ (Fin r → κ) →L[ℝ] ℝ := EuclideanSpace.proj I
  have h : L (action A v) = -∑ k, ∑ i, ∑ j, A k i j * unit k i j v I := by
    simp only [action,neg_apply,sum_apply,smul_apply,map_neg,map_sum,map_smul,smul_eq_mul]
    rfl
  refine h.trans (congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_))
  rw [Finset.sum_eq_single (I k)]
  · exact Finset.sum_congr rfl fun j _ => by rw [unit_apply,if_pos rfl]
  · exact fun i _ hi => Finset.sum_eq_zero fun j _ => by rw [unit_apply,if_neg hi.symm,mul_zero]
  · exact fun hi => absurd (Finset.mem_univ _) hi

private def exchange (k : Fin r) : (Fin r → κ) × κ ≃ (Fin r → κ) × κ where
  toFun p := (update p.1 k p.2,p.1 k)
  invFun p := (update p.1 k p.2,p.1 k)
  left_inv p := by simp
  right_inv p := by simp

omit [DecidableEq κ] in
private theorem swap (k : Fin r) (f : (Fin r → κ) → κ → ℝ) :
    (∑ I, ∑ j, f I j) = ∑ I, ∑ j, f (update I k j) (I k) := by
  simpa only [Fintype.sum_prod_type] using!
    ((exchange k).sum_comp (fun p => f p.1 p.2)).symm

/-- Skew matrices act by skew maps. -/
theorem action_skew {A : Fin r → κ → κ → ℝ} (h : ∀ k i j, A k i j = -A k j i)
    (u v : EuclideanSpace ℝ (Fin r → κ)) : ⟪action A u,v⟫ = -⟪u,action A v⟫ := by
  have he (u v : EuclideanSpace ℝ (Fin r → κ)) :
      ⟪action A u,v⟫ = -∑ k, ∑ I, ∑ j, A k (I k) j * u (update I k j) * v I := by
    rw [PiLp.inner_apply,Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    change v I * action A u I = _
    rw [action_apply,mul_neg,Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← real_inner_comm u,he,he,neg_neg,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [swap k,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [update_self,update_idem,update_eq_self,h]
  ring

end Slot

/-- The tensor bundle with the skew connection matrices A in its slots, for the derivatives in the
directions of an orthonormal frame e of the plane. -/
def CapBundle.tensor (P : Comparable K) (e : Fin 2 → X → X) (he : ∀ a, ContDiff ℝ ∞ (e a))
    (ho : ∀ x a b, P.g x (e a x) (e b x) = if a = b then 1 else 0)
    (A : Fin r → Fin 2 → κ → κ → X → ℝ) (hA : ∀ k a i j, ContDiff ℝ ∞ (A k a i j))
    (hs : ∀ k a i j x, A k a i j x = -A k a j i x) : CapBundle K (Fin r → κ) where
  plane := P
  axes := e
  smooth_axes := he
  ortho := ho
  conn a x := Slot.action fun k i j => A k a i j x
  smooth_conn a := (ContDiff.sum fun k _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (hA k a i j).smul contDiff_const).neg
  skew a x := Slot.action_skew fun k i j => hs k a i j x

/-! ## Vector bundles with a moving orthonormal frame -/

/-- A metric vector bundle over the plane with a metric connection and a smooth orthonormal frame,
in a trivialization with fibre E. -/
structure Moving (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (κ : Type*) [Fintype κ]
    [DecidableEq κ] where
  metric : X → Form E
  form : Coefficients X E
  frame : κ → X → E
  smooth_metric : ContDiff ℝ ∞ metric
  smooth_form : ContDiff ℝ ∞ form
  smooth_frame : ∀ i, ContDiff ℝ ∞ (frame i)
  symm : ∀ x v w, metric x v w = metric x w v
  ortho : ∀ x i j, metric x (frame i x) (frame j x) = if i = j then 1 else 0
  complete : ∀ x v, ∑ i, metric x v (frame i x) • frame i x = v
  compatible : ∀ x X v w, fderiv ℝ metric x X v w =
    metric x (form x X v) w + metric x v (form x X w)

namespace Moving

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (M : Moving E κ) (N : Moving F κ)

/-- The connection matrix `⟨∇_X u_i,u_j⟩` of the frame. -/
def omega (Z : X → X) (i j : κ) (x : X) : ℝ :=
  M.metric x (vec M.form univ (M.frame i) x (Z x)) (M.frame j x)

theorem omega_smooth {Z : X → X} (hZ : ContDiff ℝ ∞ Z) (i j : κ) :
    ContDiff ℝ ∞ (M.omega Z i j) := by
  have h : ContDiff ℝ ∞ fun x => vec M.form univ (M.frame i) x (Z x) := by
    simp only [vec,fderivWithin_univ]
    exact (((M.smooth_frame i).fderiv_right (by simp)).clm_apply hZ).add
      ((M.smooth_form.clm_apply hZ).clm_apply (M.smooth_frame i))
  exact (M.smooth_metric.clm_apply h).clm_apply (M.smooth_frame j)

theorem frame_diff (i : κ) (x : X) : DifferentiableAt ℝ (M.frame i) x :=
  (M.smooth_frame i).differentiable (by simp) x

/-- The metric product rule. -/
theorem pairing {Y Z : X → E} {x : X} (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x)
    (V : X) : fderiv ℝ (fun y => M.metric y (Y y) (Z y)) x V =
      M.metric x (vec M.form univ Y x V) (Z x) + M.metric x (Y x) (vec M.form univ Z x V) := by
  have hg : DifferentiableAt ℝ M.metric x := M.smooth_metric.differentiable (by simp) x
  have hd := ((hg.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt).fderiv
  refine (DFunLike.congr_fun hd V).trans ?_
  change M.metric x (Y x) (fderiv ℝ Z x V) +
    (M.metric x (fderiv ℝ Y x V) + fderiv ℝ M.metric x V (Y x)) (Z x) = _
  rw [vec,vec,fderivWithin_univ,fderivWithin_univ,add_apply,M.compatible,map_add,map_add,add_apply]
  ring

theorem omega_skew (Z : X → X) (i j : κ) (x : X) : M.omega Z i j x = -M.omega Z j i x := by
  have h := M.pairing (M.frame_diff i x) (M.frame_diff j x) (Z x)
  have hc : (fun y => M.metric y (M.frame i y) (M.frame j y)) =
      fun _ => if i = j then (1:ℝ) else 0 := funext fun y => M.ortho y i j
  rw [hc,fderiv_const_apply,zero_apply,M.symm x (M.frame i x)] at h
  change 0 = M.omega Z i j x + M.omega Z j i x at h
  linarith

theorem vec_frame (Z : X → X) (i : κ) (x : X) :
    vec M.form univ (M.frame i) x (Z x) = ∑ j, M.omega Z i j x • M.frame j x :=
  (M.complete x _).symm

/-- The components of a covariant tensor field in the frame. -/
def entries (T : X → E [×r]→L[ℝ] ℝ) (x : X) : EuclideanSpace ℝ (Fin r → κ) :=
  WithLp.toLp 2 fun I => T x fun k => M.frame (I k) x

/-- The components of a field of linear maps between two bundles. -/
def mapEntries (T : X → E →L[ℝ] F) (x : X) : EuclideanSpace ℝ (Fin 2 → κ) :=
  WithLp.toLp 2 fun I => N.metric x (T x (M.frame (I 0) x)) (N.frame (I 1) x)

theorem entries_smooth {T : X → E [×r]→L[ℝ] ℝ} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (M.entries T) := contDiff_euclidean.mpr fun I =>
  contDiffOn_univ.mp
    (Projection.eval_smooth hT.contDiffOn fun k => (M.smooth_frame (I k)).contDiffOn)

theorem mapEntries_smooth {T : X → E →L[ℝ] F} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (M.mapEntries N T) := contDiff_euclidean.mpr fun I =>
  (N.smooth_metric.clm_apply (hT.clm_apply (M.smooth_frame (I 0)))).clm_apply
    (N.smooth_frame (I 1))

omit [DecidableEq κ] in
theorem component_deriv {ι : Type*} [Fintype ι] {G : X → EuclideanSpace ℝ ι} {x : X}
    (hG : DifferentiableAt ℝ G x) (V : X) (i : ι) :
    fderiv ℝ G x V i = fderiv ℝ (fun y => G y i) x V :=
  (DFunLike.congr_fun (((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp x
    hG.hasFDerivAt).fderiv) V).symm

variable (P : Comparable K) (e : Fin 2 → X → X) (he : ∀ a, ContDiff ℝ ∞ (e a))
    (ho : ∀ x a b, P.g x (e a x) (e b x) = if a = b then 1 else 0)

/-- The bundle of covariant tensors of rank r. -/
def covariant (r : ℕ) : CapBundle K (Fin r → κ) :=
  CapBundle.tensor P e he ho (fun _ a => M.omega (e a)) (fun _ a => M.omega_smooth (he a))
    fun _ a => M.omega_skew (e a)

/-- The bundle of linear maps between two vector bundles, with the matrix of the first bundle in the
input slot and the matrix of the second bundle in the output slot. -/
def maps : CapBundle K (Fin 2 → κ) :=
  CapBundle.tensor P e he ho ![fun a => M.omega (e a),fun a => N.omega (e a)]
    (Fin.forall_fin_two.mpr ⟨fun a => M.omega_smooth (he a),fun a => N.omega_smooth (he a)⟩)
    (Fin.forall_fin_two.mpr ⟨fun a => M.omega_skew (e a),fun a => N.omega_skew (e a)⟩)

/-- The gradient of the components consists of the components of ∇T. -/
theorem covariant_gradient {T : X → E [×r]→L[ℝ] ℝ} (hT : ContDiff ℝ ∞ T) (x : X) (a : Fin 2)
    (I : Fin r → κ) : (M.covariant P e he ho r).gradient (M.entries T) x a I =
      ten M.form univ T x (e a x) fun k => M.frame (I k) x := by
  have hd : DifferentiableAt ℝ (M.entries T) x := (M.entries_smooth hT).differentiable (by simp) x
  have h := ten_rule (γ := M.form) (x := x) uniqueDiffWithinAt_univ
    (hT.differentiable (by simp) x).differentiableWithinAt
    (Y := fun k y => M.frame (I k) y) (fun k => (M.frame_diff _ x).differentiableWithinAt) (e a x)
  rw [fderivWithin_univ] at h
  have hc (k : Fin r) : T x (update (fun l => M.frame (I l) x) k
      (vec M.form univ (fun y => M.frame (I k) y) x (e a x))) =
        ∑ j, M.omega (e a) (I k) j x * M.entries T x (update I k j) := by
    refine (congrArg (fun w => T x (update (fun l => M.frame (I l) x) k w))
      (M.vec_frame (e a) (I k) x)).trans ?_
    refine (map_sum ((T x).toContinuousLinearMap (fun l => M.frame (I l) x) k) _ _).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    refine (map_smul ((T x).toContinuousLinearMap (fun l => M.frame (I l) x) k) _ _).trans
      (congrArg (M.omega (e a) (I k) j x * ·) (congrArg (T x) (funext fun l => ?_)))
    by_cases hl : l = k
    · subst hl
      rw [update_self,update_self]
    · rw [update_of_ne hl,update_of_ne hl]
  rw [Finset.sum_congr rfl fun k _ => hc k] at h
  rw [CapBundle.gradient_apply,PiLp.add_apply,component_deriv hd]
  change fderiv ℝ (fun y => T y fun k => M.frame (I k) y) x (e a x) + Slot.action _ _ I = _
  rw [h,Slot.action_apply]
  exact add_neg_cancel_right _ _

/-- The gradient of the components of a linear map consists of the components of its derivative
`(∇_XT)(Y) = ∇_X(TY) - T(∇_XY)`. -/
theorem maps_gradient {T : X → E →L[ℝ] F} (hT : ContDiff ℝ ∞ T) (x : X) (a : Fin 2)
    (I : Fin 2 → κ) : (M.maps N P e he ho).gradient (M.mapEntries N T) x a I =
      N.metric x (mapDeriv N.form M.form univ T x (e a x) (M.frame (I 0) x))
        (N.frame (I 1) x) := by
  have hd : DifferentiableAt ℝ (M.mapEntries N T) x :=
    (M.mapEntries_smooth N hT).differentiable (by simp) x
  have ht : DifferentiableAt ℝ T x := hT.differentiable (by simp) x
  have hy : DifferentiableAt ℝ (fun y => T y (M.frame (I 0) y)) x := ht.clm_apply (M.frame_diff _ x)
  have h := N.pairing hy (N.frame_diff (I 1) x) (e a x)
  have h₁ : vec N.form univ (fun y => T y (M.frame (I 0) y)) x (e a x) =
      mapDeriv N.form M.form univ T x (e a x) (M.frame (I 0) x) +
        T x (vec M.form univ (M.frame (I 0)) x (e a x)) := by
    rw [vec,vec,fderivWithin_univ,fderivWithin_univ,mapDeriv,fderivWithin_univ,
      (ht.hasFDerivAt.clm_apply (M.frame_diff (I 0) x).hasFDerivAt).fderiv]
    simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      map_add]
    abel
  rw [h₁,M.vec_frame,N.vec_frame] at h
  simp only [map_add,add_apply,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] at h
  rw [CapBundle.gradient_apply,PiLp.add_apply,component_deriv hd]
  change fderiv ℝ (fun y => N.metric y (T y (M.frame (I 0) y)) (N.frame (I 1) y)) x (e a x) +
    Slot.action _ _ I = _
  rw [h,Slot.action_apply,Fin.sum_univ_two]
  have h₂ : (∑ j, M.omega (e a) (I 0) j x * M.mapEntries N T x (update I 0 j)) =
      ∑ j, M.omega (e a) (I 0) j x * N.metric x (T x (M.frame j x)) (N.frame (I 1) x) :=
    Finset.sum_congr rfl fun j _ => by
      simp [mapEntries]
  have h₃ : (∑ j, N.omega (e a) (I 1) j x * M.mapEntries N T x (update I 1 j)) =
      ∑ j, N.omega (e a) (I 1) j x * N.metric x (T x (M.frame (I 0) x)) (N.frame j x) :=
    Finset.sum_congr rfl fun j _ => by
      simp [mapEntries]
  change _ + -((∑ j, M.omega (e a) (I 0) j x * M.mapEntries N T x (update I 0 j)) +
    ∑ j, N.omega (e a) (I 1) j x * M.mapEntries N T x (update I 1 j)) = _
  rw [h₂,h₃]
  ring

end Moving
end Curvature.Optical.FixedFace
