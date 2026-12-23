import Curvature.Optical.FixedFace.Components
import Curvature.Optical.FixedFace.Projections.Turn

/-!
# The optical projections of the second form and the acceleration

Definition `st:fd109-1:energy-fields`, the fields. With `V = b∇U` the slices split into V and the
screens. The covector `a^♭ = d log n` and the second form k give the scalars and screen covectors
of the definition over the whole slab. A screen covector is given by a slice covector, of which
only the values on the screen are used. The connection `∇^P` over the slab extends a screen tensor
by the screen projection, and on the face it is the connection of the plane energy.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase (Interval.model)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField Smooth)

variable {S Λ η K : ℝ} (B : Lapse.Data S Λ η) {r : ℕ}

/-- The covector `a^♭ = d log n` of the acceleration on the slices. -/
def acceleration (p : ChartPoint) : ChartSpace →L[ℝ] ℝ := B.dx (fun y => Real.log (B.n y)) p

/-- The electric form `𝓔(X,Y) = g(R(X,T)T,Y)` on slice vectors. -/
def electric (p : ChartPoint) (Y Z : ChartSpace) : ℝ := B.four p (0,Y) (B.T p) (0,Z) (B.T p)

theorem log_smooth : ContDiffOn ℝ ∞ (fun y => Real.log (B.n y)) (Lapse.slab S) :=
  B.lapse_smooth.log fun _ hz => (B.n_pos hz).ne'

theorem acceleration_smooth : ContDiffOn ℝ ∞ (acceleration B) (Lapse.slab S) :=
  B.dx_smooth (log_smooth B)

/-- The acceleration in the adapted frame has the entries `a_i = (A_0)^i_0`. -/
theorem acceleration_entry {p : ChartPoint} (hp : p ∈ Lapse.slab S) (i : Fin 3) :
    acceleration B p (B.e i.succ p).2 = B.aa i p := by
  rw [← B.log_lapse hp i]
  exact congrArg (fderivWithin ℝ (fun y => Real.log (B.n y)) (Lapse.slab S) p)
    (B.e_succ hp i).symm

theorem second_entry (p : ChartPoint) (i j : Fin 3) :
    B.product.k p (B.e i.succ p).2 (B.e j.succ p).2 = B.kk i j p :=
  (congrFun (congrFun (congrFun B.kk_eq_entry i) j) p).symm

/-- The connection `∇^E_X` on slice tensors is induced by `Π_Σ D_X` on slice vectors, for every
spacetime direction X. -/
theorem nablaE_rule {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ} {p : ChartPoint}
    (hp : p ∈ Lapse.slab S) (hR : DifferentiableWithinAt ℝ R (Lapse.slab S) p)
    {Y : Fin r → ChartPoint → ChartSpace}
    (hY : ∀ i, DifferentiableWithinAt ℝ (Y i) (Lapse.slab S) p) (W : ChartPoint) :
    fderivWithin ℝ (fun y => R y fun i => Y i y) (Lapse.slab S) p W =
      nablaE B.toFramed R p W (fun i => Y i p) + ∑ i, R p (update (fun j => Y j p) i
        (B.derivative (fun y => (0,Y i y)) p W).2) := by
  refine (ten_rule (γ := slice B.toFramed id (Lapse.slab S)) (B.unique p hp) hR hY W).trans
    (congrArg _ (Finset.sum_congr rfl fun i _ => congrArg (R p) (congrArg _ ?_)))
  refine (vec_along (B := B.toFramed) (φ := id) (hY i) (mapsTo_id _) differentiableWithinAt_id
    (B.unique p hp) hp W).trans ?_
  rw [slab_deriv B.length hp]
  rfl

namespace Charts

variable {B} (C : Charts B K)

/-- The scalar `a_V = g(a,V)`. -/
def accNormal (p : ChartPoint) : ℝ := acceleration B p (V B C.U p)

/-- The scalar `δ = k(V,V)`. -/
def delta (p : ChartPoint) : ℝ := B.product.k p (V B C.U p) (V B C.U p)

/-- The screen covector `κ = k(V,·)`. -/
def kappa (p : ChartPoint) : ChartSpace →L[ℝ] ℝ := B.product.k p (V B C.U p)

/-- The screen covector `κ̄ = κ - a_P`. -/
def kappaBar (p : ChartPoint) : ChartSpace →L[ℝ] ℝ := C.kappa p - acceleration B p

/-- The scalar `d = δ - a_V`. -/
def deltaMinus (p : ChartPoint) : ℝ := C.delta p - C.accNormal p

/-- The scalar `ν = δ + a_V`. -/
def deltaPlus (p : ChartPoint) : ℝ := C.delta p + C.accNormal p

/-- The screen covector `ζ = κ + d_P log b`. -/
def zeta (p : ChartPoint) : ChartSpace →L[ℝ] ℝ :=
  C.kappa p + B.dx (fun y => Real.log (b B C.U y)) p

/-- The form `χ(X,Y) = g(D_X L,Y)`, used on the screens. -/
def nullForm (p : ChartPoint) : Form ChartSpace :=
  pullForm (ContinuousLinearMap.inr ℝ ℝ ChartSpace) ((B.metric p).comp (B.derivative (L B C.U) p))

/-- The screen form `θ = χ + k_P`. -/
def theta (p : ChartPoint) : Form ChartSpace := C.nullForm p + B.product.k p

/-- The rank list `(1,1,0,0,2)`. -/
def rank : Fin 5 → ℕ := ![1,1,0,0,2]

/-- The five screen tensors `(κ,κ̄,d,ν,k_P)` over the slab. -/
def slabField : (i : Fin 5) → ChartPoint → ChartSpace [×rank i]→L[ℝ] ℝ
  | 0 => fun p => one (C.kappa p)
  | 1 => fun p => one (C.kappaBar p)
  | 2 => fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => _) (C.deltaMinus p)
  | 3 => fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => _) (C.deltaPlus p)
  | 4 => fun p => two (B.product.k p)

/-! ## The connection of the screens over the slab -/

/-- The connection `∇^P_X` on screen tensors for any spacetime direction X. The tensor is extended
by the screen projection in every slot, differentiated with `∇^E` and restricted to the screen. -/
def nablaP (R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ) (p X : ChartPoint) :
    ChartSpace [×r]→L[ℝ] ℝ :=
  (nablaE B.toFramed (Projection.pull (fun y => orth (B.g y) (V B C.U y)) R) p
    X).compContinuousLinearMap fun _ => orth (B.g p) (V B C.U p)

variable (v : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 S) {z : Base}

/-- The restriction of a screen tensor to the face, as a tensor on the section vectors. -/
def faceField (R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ) : SlabField 0 r := fun z =>
  (Tensor.covariantEquiv X r).symm
    ((R (C.faceIn v z)).compContinuousLinearMap fun _ => slope C v z).toMultilinearMap

theorem form_faceField (R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ) (z : Base) (w : Fin r → X) :
    form (C.faceField v R z) w = R (C.faceIn v z) fun i => slope C v z (w i) := by
  change Tensor.covariantEquiv X r ((Tensor.covariantEquiv X r).symm _) w = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The fields `F_1,…,F_5 = (κ,κ̄,d,ν,k_P)` on the face. -/
def energyField (i : Fin 5) : SlabField 0 (rank i) := C.faceField v (C.slabField i)

theorem orth_smooth :
    ContDiffOn ℝ ∞ (fun y => orth (B.g y) (V B C.U y)) (Lapse.slab S) := by
  have hg := Lapse.Framed.regular B.smooth_g
  have hV := C.V_smooth.smooth
  exact contDiffOn_clm_apply.mpr fun w => contDiffOn_const.sub
    (((hg.clm_apply hV).clm_apply contDiffOn_const).smul hV)

include hs in
theorem slope_orth (hz : z ∈ domain s) (w : X) :
    orth (B.g (C.faceIn v z)) (V B C.U (C.faceIn v z)) (slope C v z w) = slope C v z w := by
  rw [orth_apply,slope_screen C v hs hz,zero_smul,sub_zero]

include hs in
theorem faceField_smooth {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ}
    (hR : ContDiffOn ℝ ∞ R (Lapse.slab S)) : Smooth s (C.faceField v R) :=
  smooth_iff.mpr fun _ => (eval_smooth (hR.comp (C.faceIn_on v hs) (C.faceIn_maps v hs))
    fun _ => (slope_smooth C v hs).clm_apply contDiffOn_const).congr
      fun z _ => C.form_faceField v R z _

/-- The defining product rule of `∇^P` over the slab. For slice fields tangent to the screens it
uses the screen projections of their derivatives. -/
theorem nablaP_rule {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ} {p : ChartPoint}
    (hp : p ∈ Lapse.slab S) (hR : DifferentiableWithinAt ℝ R (Lapse.slab S) p)
    {Y : Fin r → ChartPoint → ChartSpace}
    (hY : ∀ i, DifferentiableWithinAt ℝ (Y i) (Lapse.slab S) p)
    (hV : ∀ i, ∀ y ∈ Lapse.slab S, B.g y (V B C.U y) (Y i y) = 0) (W : ChartPoint) :
    fderivWithin ℝ (fun y => R y fun i => Y i y) (Lapse.slab S) p W =
      C.nablaP R p W (fun i => Y i p) + ∑ i, R p (update (fun j => Y j p) i
        (orth (B.g p) (V B C.U p) (vec (slice B.toFramed id (Lapse.slab S)) (Lapse.slab S)
          (Y i) p W))) := by
  have ho (i : Fin r) {y : ChartPoint} (hy : y ∈ Lapse.slab S) :
      orth (B.g y) (V B C.U y) (Y i y) = Y i y := by
    rw [orth_apply,hV i y hy,zero_smul,sub_zero]
  have hd := (C.orth_smooth p hp).differentiableWithinAt (by simp)
  have h := ten_rule (γ := slice B.toFramed id (Lapse.slab S)) (B.unique p hp)
    (pull_diff hR hd) hY W
  have he : fderivWithin ℝ (fun y => Projection.pull (fun y => orth (B.g y) (V B C.U y)) R y
      fun i => Y i y) (Lapse.slab S) p = fderivWithin ℝ (fun y => R y fun i => Y i y)
        (Lapse.slab S) p :=
    fderivWithin_congr (fun y hy => congrArg (R y) (funext fun i => ho i hy))
      (congrArg (R p) (funext fun i => ho i hp))
  rw [he] at h
  rw [h]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · exact congrArg (nablaE B.toFramed _ p W) (funext fun i => (ho i hp).symm)
  · refine congrArg (R p) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [update_self,update_self]
      rfl
    · rw [update_of_ne hj,update_of_ne hj]
      exact ho j hp

/-- On the face the connection of the plane energy is `∇^P`, in every direction of the face. -/
theorem cov_faceField {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ}
    (hR : ContDiffOn ℝ ∞ R (Lapse.slab S)) (hz : z ∈ domain s) (W : Base) (w : Fin r → X) :
    form ((C.plane v hs).cov (C.faceField v R) W z) w =
      C.nablaP R (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) (domain s) z W)
        fun i => slope C v z (w i) := by
  have hm := C.faceIn_maps v hs
  have hd := (C.faceIn_on v hs z hz).differentiableWithinAt (by simp)
  have hu := domain_unique hs z hz
  have hr := (hR _ (hm hz)).differentiableWithinAt (by simp)
  have ho := (C.orth_smooth _ (hm hz)).differentiableWithinAt (by simp)
  have hl (i : Fin r) : DifferentiableWithinAt ℝ (fun y => slope C v y (w i)) (domain s) z :=
    ((slope_smooth C v hs z hz).differentiableWithinAt (by simp)).clm_apply
      (differentiableWithinAt_const _)
  let R' := Projection.pull (fun y => orth (B.g y) (V B C.U y)) R
  have hR' : DifferentiableWithinAt ℝ R' (Lapse.slab S) (C.faceIn v z) := pull_diff hr ho
  have h₁ := ten_rule (γ := slice B.toFramed (C.faceIn v) (domain s)) hu
    (T := fun y => R' (C.faceIn v y)) (hR'.comp z hd hm) hl W
  rw [ten_along (B := B.toFramed) hR' hm hd hu hz W] at h₁
  have he : fderivWithin ℝ (fun y => R' (C.faceIn v y) fun i => slope C v y (w i)) (domain s) z =
      fderivWithin ℝ (fun y => form (C.faceField v R y) w) (domain s) z :=
    fderivWithin_congr (fun y hy => (congrArg (R (C.faceIn v y))
      (funext fun i => C.slope_orth v hs hy _)).trans (C.form_faceField v R y w).symm)
      ((congrArg (R (C.faceIn v z)) (funext fun i => C.slope_orth v hs hz _)).trans
        (C.form_faceField v R z w).symm)
  have h₂ := cov_form (H := C.plane v hs) (C.faceField_smooth v hs hR) hz W (Y := fun i _ => w i)
    fun _ => differentiableWithinAt_const _
  have hs' (i : Fin r) : form (C.faceField v R z)
      (update (fun j => w j) i (vectorCov (C.plane v hs) (fun _ => w i) z W)) =
        R' (C.faceIn v z) (update (fun j => slope C v z (w j)) i
          (vec (slice B.toFramed (C.faceIn v) (domain s)) (domain s)
            (fun y => slope C v y (w i)) z W)) := by
    rw [form_faceField]
    refine congrArg (R (C.faceIn v z)) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [update_self,update_self]
      exact slope_vectorCov C v hs hz (differentiableWithinAt_const _) W
    · rw [update_of_ne hj,update_of_ne hj]
      exact (C.slope_orth v hs hz _).symm
  refine h₂.trans ((congrArg₂ (· - ·) ((DFunLike.congr_fun he W).symm.trans h₁)
    (Finset.sum_congr rfl fun i _ => hs' i)).trans ?_)
  rw [add_sub_cancel_right]
  exact congrArg (nablaE B.toFramed R' _ _) (funext fun i => (C.slope_orth v hs hz _).symm)

/-! ## The components of the cylinder over the face -/

section Cylinder

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "𝓐" => C.cylinder v hs

theorem cylinder_k (hz : z ∈ domain s) {x y : TangentSpace Interval.model (C.face v z)}
    {x' y' : ChartSpace} (hx : dι (C.face v z) x = (0,x')) (hy : dι (C.face v z) y = (0,y')) :
    (𝓐).k (C.face v z) x y = B.product.k (C.faceIn v z) x' y' := by
  refine (second B (C.face v z) x y).trans ?_
  rw [hx,hy,C.incl_face v (times_mem hs hz),B.product_k]
  exact (B.k_pair _ _ _).symm

include hs in
theorem normal_face (hz : z ∈ domain s) : dι (C.face v z)
    (Cylinder.N Interval.model (metric B) (clock B) C.u (C.face v z)) =
      (0,V B C.U (C.faceIn v z)) := by
  rw [C.N_cylinder,C.incl_face v (times_mem hs hz)]

theorem lift_face (hz : z ∈ domain s) (w : X) :
    dι (C.face v z) ((𝓐).lift z w) = (0,slope C v z w) := C.cylinder_lift v hs hz w

include hs in
theorem cylinder_log (hz : z ∈ domain s) {x : TangentSpace Interval.model (C.face v z)}
    {x' : ChartSpace} (hx : dι (C.face v z) x = (0,x')) :
    mvfderiv Interval.model (Real.log ∘ lapse Interval.model (metric B) (clock B)) (C.face v z) x =
      acceleration B (C.faceIn v z) x' := by
  have h : Real.log ∘ lapse Interval.model (metric B) (clock B) =
      (fun y => Real.log (B.n y)) ∘ incl := funext fun q => congrArg Real.log (lapse_eq B q)
  rw [h,setting_deriv B _ (log_smooth B),hx,C.incl_face v (times_mem hs hz)]
  rfl

theorem cylinder_δ (hz : z ∈ domain s) : (𝓐).δ z = C.delta (C.faceIn v z) :=
  C.cylinder_k v hs hz (C.normal_face v hs hz) (C.normal_face v hs hz)

theorem cylinder_defect (hz : z ∈ domain s) : (𝓐).defect z = C.deltaMinus (C.faceIn v z) :=
  congrArg₂ (· - ·) (C.cylinder_δ v hs hz) (C.cylinder_log v hs hz (C.normal_face v hs hz))

theorem cylinder_κ (hz : z ∈ domain s) (w : X) :
    (𝓐).κ z w = C.kappa (C.faceIn v z) (slope C v z w) :=
  C.cylinder_k v hs hz (C.normal_face v hs hz) (C.lift_face v hs hz w)

theorem cylinder_κBar (hz : z ∈ domain s) (w : X) :
    (𝓐).κBar z w = C.kappaBar (C.faceIn v z) (slope C v z w) :=
  congrArg₂ (· - ·) (C.cylinder_κ v hs hz w) (C.cylinder_log v hs hz (C.lift_face v hs hz w))

theorem cylinder_kP (hz : z ∈ domain s) (w w' : X) :
    (𝓐).kP z w w' = B.product.k (C.faceIn v z) (slope C v z w) (slope C v z w') :=
  C.cylinder_k v hs hz (C.lift_face v hs hz w) (C.lift_face v hs hz w')

theorem cylinder_θ (hz : z ∈ domain s) (w w' : X) :
    (𝓐).θ z w w' = C.theta (C.faceIn v z) (slope C v z w) (slope C v z w') :=
  congrArg₂ (· + ·) (C.cylinder_χ v hs hz w w') (C.cylinder_kP v hs hz w w')

end Cylinder

theorem faceField_one (a : ChartPoint → ChartSpace →L[ℝ] ℝ) :
    C.faceField v (fun p => one (a p)) = screenOne C v a :=
  funext fun z => form_ext fun w => by
    rw [form_faceField,screenOne,form_covector]
    rfl

theorem faceField_two (Q : ChartPoint → Form ChartSpace) :
    C.faceField v (fun p => two (Q p)) = screenTwo C v Q :=
  funext fun z => form_ext fun w => by
    rw [form_faceField,screenTwo,form_bilinear]
    rfl

theorem faceField_scalar (f : ChartPoint → ℝ) : C.faceField v (fun p =>
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => ChartSpace) (f p)) =
      scalar fun z => f (C.faceIn v z) :=
  funext fun z => form_ext fun w => by
    rw [form_faceField,form_scalar]
    rfl

theorem energyField_zero : C.energyField v 0 = mixedTwo C v B.product.k := C.faceField_one v _

theorem energyField_one :
    C.energyField v 1 = mixedTwo C v B.product.k - screenOne C v (acceleration B) :=
  (C.faceField_one v C.kappaBar).trans <| funext fun z => form_ext fun w => by
    have h : form ((mixedTwo C v B.product.k - screenOne C v (acceleration B)) z) w =
        form (mixedTwo C v B.product.k z) w - form (screenOne C v (acceleration B) z) w :=
      congrFun (congrArg DFunLike.coe (map_sub (Tensor.covariantEquiv X 1) _ _)) w
    rw [h,mixedTwo,screenOne,screenOne,form_covector,form_covector,form_covector]
    rfl

theorem energyField_two :
    C.energyField v 2 = normalTwo C v B.product.k - normalOne C v (acceleration B) :=
  (C.faceField_scalar v C.deltaMinus).trans <| funext fun z => form_ext fun w => by
    have h : form ((normalTwo C v B.product.k - normalOne C v (acceleration B)) z) w =
        form (normalTwo C v B.product.k z) w - form (normalOne C v (acceleration B) z) w :=
      congrFun (congrArg DFunLike.coe (map_sub (Tensor.covariantEquiv X 0) _ _)) w
    rw [h,normalTwo,normalOne,form_scalar,form_scalar,form_scalar]
    rfl

theorem energyField_three :
    C.energyField v 3 = normalTwo C v B.product.k + normalOne C v (acceleration B) :=
  (C.faceField_scalar v C.deltaPlus).trans <| funext fun z => form_ext fun w => by
    rw [Pi.add_apply,form_add,normalTwo,normalOne,form_scalar,form_scalar,form_scalar]
    rfl

theorem energyField_four : C.energyField v 4 = screenTwo C v B.product.k := C.faceField_two v _

end Charts
end Curvature.Optical.FixedFace
