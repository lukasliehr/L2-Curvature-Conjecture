import Curvature.Initial.AngularIncrement.Mixed
import Curvature.Initial.DiagonalNormal
import Curvature.Optical.InitialCap.Bridge
import Curvature.Optical.InitialCap.Expansion.Operators

/-!
# Pointwise identities for the cap fields

For step 1 of Lemma `st:fd096-3:expansion`. With the inward normal `N` and its covariant
derivative, the leaf form, the tangential derivative of the lapse and the first angular
derivatives of the null form and of the torsion are written in terms of ambient first
derivatives of the metric, of the normal and of the angular derivative of the leaf form.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis Gradient classicalGradient)
open Coercivity (radial radial_unit)
open AngularIncrement (spatial extend angular)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

local notation "𝒜" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

/-! ## Calculus in the direction -/

section Calculus
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem smooth_bilin (B : E →L[ℝ] F →L[ℝ] G) {w : Sphere} {z : Sphere → E} {z' : Sphere → F}
    (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w) (hz' : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ z' w) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,G) ∞ (fun q => B (z q) (z' q)) w :=
  B.isBoundedBilinearMap.contDiff.contMDiff.contMDiffAt.comp w (hz.prodMk_space hz')

theorem smooth_map (L : E →L[ℝ] F) {w : Sphere} {z : Sphere → E}
    (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ (fun q => L (z q)) w :=
  L.contDiff.contMDiff.contMDiffAt.comp w hz

theorem smooth_add {w : Sphere} {z z' : Sphere → E} (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w)
    (hz' : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z' w) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ (fun q => z q + z' q) w := hz.add hz'

theorem smooth_neg {w : Sphere} {z : Sphere → E} (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ (fun q => -z q) w := hz.neg

theorem smooth_const (c : E) (w : Sphere) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ (fun _ : Sphere => c) w := contMDiffAt_const

theorem angle_bilin (B : E →L[ℝ] F →L[ℝ] G) {w : Sphere} {z : Sphere → E} {z' : Sphere → F}
    (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w) (hz' : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ z' w)
    (e : planeAt w) : AngularChain.d (fun q => B (z q) (z' q)) w e =
      B (AngularChain.d z w e) (z' w) + B (z w) (AngularChain.d z' w e) := by
  have hp : ContMDiffAt (𝓡 2) 𝓘(ℝ,E × F) ∞ (fun q => (z q,z' q)) w := hz.prodMk_space hz'
  have h₁ := (angle_map (ContinuousLinearMap.fst ℝ E F) hp e e).1
  have h₂ := (angle_map (ContinuousLinearMap.snd ℝ E F) hp e e).1
  have h := AngularChain.first_at (A := fun q : E × F => B q.1 q.2)
    B.isBoundedBilinearMap.contDiff.contDiffAt hp e
  have hd := (B.isBoundedBilinearMap.hasFDerivAt (z w,z' w)).fderiv
  refine h.trans ?_
  rw [hd,IsBoundedBilinearMap.deriv_apply]
  change B (z w) (AngularChain.d (fun q => (z q,z' q)) w e).2 +
    B (AngularChain.d (fun q => (z q,z' q)) w e).1 (z' w) = _
  rw [show (AngularChain.d (fun q => (z q,z' q)) w e).1 = AngularChain.d z w e from h₁.symm,
    show (AngularChain.d (fun q => (z q,z' q)) w e).2 = AngularChain.d z' w e from h₂.symm,
    add_comm]

omit [NormedSpace ℝ F] in
theorem angle_const [NormedSpace ℝ F] (c : F) (w : Sphere) (e : planeAt w) :
    AngularChain.d (fun _ : Sphere => c) w e = 0 := by
  change fderiv ℝ (fun _ : Ambient => c) w.val e.val = 0
  rw [fderiv_fun_const,Pi.zero_apply,_root_.zero_apply]

/-- The derivative recovered from the gradient. -/
def ofGradient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Gradient 3 E →L[ℝ] (Ambient →L[ℝ] E) :=
  ∑ i : Fin 3, (ContinuousLinearMap.smulRightL ℝ Ambient E (EuclideanSpace.proj i)).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => E) i)

theorem ofGradient_eq (f : Ambient → E) (x : Ambient) :
    ofGradient E (classicalGradient f x) = fderiv ℝ f x := by
  ext v
  conv_rhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  rw [ofGradient,_root_.sum_apply,_root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (map_smul (fderiv ℝ f x) _ _).symm

variable {J : Sphere → Ambient → E}
    (hJ : ContMDiff 𝒜 𝓘(ℝ,E) ∞ (fun z : Ambient × Sphere => J z.2 z.1))
include hJ

theorem fixed_smooth (x : Ambient) (w : Sphere) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ (fun z => J z x) w :=
  (hJ.comp (contMDiff_const.prodMk contMDiff_id)) w

theorem level_smooth (w : Sphere) : ContDiff ℝ ∞ (J w) :=
  (hJ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff

theorem joint_fderiv :
    ContMDiff 𝒜 𝓘(ℝ,Ambient →L[ℝ] E) ∞ (fun z : Ambient × Sphere => fderiv ℝ (J z.2) z.1) := by
  have h := (ofGradient E).contMDiff.comp (AngularIncrement.spatial_smooth hJ)
  exact h.congr fun z => (ofGradient_eq (J z.2) z.1).symm

/-- Angular and spatial derivatives commute. -/
theorem delta_fderiv (w : Sphere) (x : Ambient) (e : planeAt w) :
    delta (fun z y => fderiv ℝ (J z) y) w x e = fderiv ℝ (fun y => delta J w y e) x := by
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ,Gradient 3 E) ∞
      (fun z => spatial (fun q : Ambient × Sphere => J q.2 q.1) (x,z)) w :=
    ((AngularIncrement.spatial_smooth hJ).comp (contMDiff_const.prodMk contMDiff_id)) w
  have h₁ := (angle_map (ofGradient E) hs e e).1
  have h₂ := AngularIncrement.gradient_angular hJ w e x
  have h₃ : (fun z => ofGradient E (spatial (fun q : Ambient × Sphere => J q.2 q.1) (x,z))) =
      fun z => fderiv ℝ (J z) x := funext fun z => ofGradient_eq (J z) x
  rw [h₃] at h₁
  refine h₁.trans ?_
  rw [show AngularChain.d (fun z => spatial (fun q : Ambient × Sphere => J q.2 q.1) (x,z)) w e =
    _ from h₂,ofGradient_eq]
  rfl

theorem delta_smooth (w : Sphere) (e : planeAt w) : ContDiff ℝ ∞ (fun x => delta J w x e) := by
  let v : Ambient × Sphere → E := fun q => J q.2 q.1
  have hv : ContMDiff 𝒜 𝓘(ℝ,E) ∞ v := hJ
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hs := AngularIncrement.smooth_extend hv x w
  have hh : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (extend v) (y,w.val) :=
    (Continuous.prodMk_left w.val).continuousAt.eventually
      (((hs.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).eventually (by simp)).mono
        fun _ ht => ht.differentiableAt one_ne_zero)
  have hd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (extend v) (y,w.val) ((0:Ambient),e.val)) x :=
    ((hs.fderiv_right (m := ∞) (by simp)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  refine hd.congr_of_eventuallyEq (hh.mono fun y hy => ?_)
  exact DFunLike.congr_fun (hy.hasFDerivAt.comp w.val
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) y w.val)).fderiv e.val

end Calculus

/-! ## The normal and its covariant derivative -/

variable (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) (x : Ambient)

/-- The covariant derivative of the inward normal. -/
def Slice.DN : Ambient →L[ℝ] Ambient := (C.phys w).nabla (C.N w) x

/-- The covariant derivative of the angular derivative of the normal. -/
def Slice.DW (e : planeAt w) : Ambient →L[ℝ] Ambient :=
  (C.phys w).nabla (fun y => C.W w y e) x

section Pointwise
include r

theorem domain_all : x ∈ (C.phys w).Ω := r.regular x w

theorem N_eq : C.N w = -r.N w := funext fun x => bridge_N C r w x

theorem DN_eq : C.DN w x = -(r.cartesian.nabla (r.N w) x) := by
  ext1 v
  rw [Slice.DN,N_eq C r]
  change fderiv ℝ (-r.N w) x v + (r.cartesian.Γ x) v ((-r.N w) x) =
    -(fderiv ℝ (r.N w) x v + (r.cartesian.Γ x) v (r.N w x))
  rw [fderiv_neg,Pi.neg_apply,map_neg,_root_.neg_apply,neg_add]

theorem N_unit : field C.g x (C.N w x) (C.N w x) = 1 := by
  rw [bridge_N C r,(field C.g x).map_neg,_root_.neg_apply,map_neg,neg_neg]
  exact (r.phase w).unit (mem_univ x)

theorem dot_symm (a b : Ambient) : field C.g x a b = field C.g x b a :=
  r.cartesian.symmetric (mem_univ x) a b

omit r in
theorem proj_apply (a : Ambient) :
    C.proj w x a = a - field C.g x (C.N w x) a • C.N w x := rfl

theorem proj_normal (a : Ambient) : field C.g x (C.N w x) (C.proj w x a) = 0 := by
  rw [proj_apply C,map_sub,map_smul,N_unit C r,smul_eq_mul,mul_one,sub_self]

theorem proj_proj (a : Ambient) : C.proj w x (C.proj w x a) = C.proj w x a := by
  rw [proj_apply C w x (C.proj w x a),proj_normal C r,zero_smul,sub_zero]

theorem DN_normal (a : Ambient) : field C.g x (C.DN w x a) (C.N w x) = 0 := by
  rw [DN_eq C r,bridge_N C r,_root_.neg_apply,(field C.g x).map_neg,_root_.neg_apply,map_neg,
    neg_neg]
  exact (r.phase w).normal_tangent (mem_univ x) a

theorem theta_eq (a b : Ambient) : C.theta w x a b =
    -field C.g x (C.DN w x (C.proj w x a)) (C.proj w x b) := by
  rw [bridge_theta C r,DN_eq C r,bridge_proj C r,_root_.neg_apply,map_neg,_root_.neg_apply,neg_neg]
  exact (r.phase w).theta_apply x a b

theorem dlogb_eq (a : Ambient) : C.dlogb w x a =
    -field C.g x (C.DN w x (C.N w x)) (C.proj w x a) := by
  have h := (r.phase w).alpha_pair (mem_univ x) ((r.phase w).project_mem (mem_univ x) a)
  have hb : (fun y => Real.log (C.b w y)) = (r.phase w).logA :=
    funext fun y => congrArg Real.log (bridge_b C r w y)
  have ha : C.DN w x (C.N w x) = (r.phase w).alpha x := by
    rw [DN_eq C r,bridge_N C r,_root_.neg_apply,map_neg,neg_neg]
    rfl
  rw [ha,bridge_proj C r]
  change fderiv ℝ (fun y => Real.log (C.b w y)) x (C.proj w x a) = _
  rw [hb,bridge_proj C r]
  exact (neg_eq_iff_eq_neg.mpr h).symm

theorem b_pos : 0 < C.b w x := by
  rw [bridge_b C r]
  exact (r.phase w).a_pos (mem_univ x)

/-! ## Angular derivatives -/

theorem N_joint : ContMDiff 𝒜 𝓘(ℝ,Ambient) ∞ (fun z : Ambient × Sphere => C.N z.2 z.1) :=
  (bridge_smooth C r).2

theorem W_smooth (e : planeAt w) : ContDiff ℝ ∞ (fun y => C.W w y e) :=
  delta_smooth (N_joint C r) w e

theorem W_normal (e : planeAt w) : field C.g x (C.W w x e) (C.N w x) = 0 := by
  have hn := fixed_smooth (N_joint C r) x w
  have h := angle_bilin (field C.g x) hn hn e
  have hc : (fun q => field C.g x (C.N q x) (C.N q x)) = fun _ => (1:ℝ) :=
    funext fun q => N_unit C r q x
  rw [hc,angle_const,dot_symm C r x (C.N w x)] at h
  change 0 = field C.g x (C.W w x e) (C.N w x) + field C.g x (C.W w x e) (C.N w x) at h
  linarith

omit r in
/-- The rank one operators of the projections. -/
def rankOne (G : Chart.Form Ambient) : Ambient →L[ℝ] Ambient →L[ℝ] (Ambient →L[ℝ] Ambient) :=
  (ContinuousLinearMap.smulRightL ℝ Ambient Ambient).comp G

omit r in
theorem rankOne_apply (G : Chart.Form Ambient) (a b c : Ambient) :
    rankOne G a b c = G a c • b := rfl

omit r in
theorem proj_rank : C.proj w x =
    ContinuousLinearMap.id ℝ Ambient + -rankOne (field C.g x) (C.N w x) (C.N w x) :=
  sub_eq_add_neg _ _

theorem rank_fixed : ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient →L[ℝ] Ambient) ∞
    (fun q => rankOne (field C.g x) (C.N q x) (C.N q x)) w :=
  smooth_bilin _ (fixed_smooth (N_joint C r) x w) (fixed_smooth (N_joint C r) x w)

theorem proj_fixed : ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient →L[ℝ] Ambient) ∞
    (fun q => C.proj q x) w :=
  (smooth_add (smooth_const (ContinuousLinearMap.id ℝ Ambient) w)
    (smooth_neg (rank_fixed C r w x))).congr_of_eventuallyEq
      (Eventually.of_forall fun q => proj_rank C q x)

theorem delta_proj (e : planeAt w) (a : Ambient) : delta C.proj w x e a =
    -(field C.g x (C.W w x e) a • C.N w x + field C.g x (C.N w x) a • C.W w x e) := by
  have hn := fixed_smooth (N_joint C r) x w
  have h := angle_bilin (rankOne (field C.g x)) hn hn e
  have h₁ := (angle_neg (rank_fixed C r w x) e e).1
  have h₂ := (angle_add (smooth_const (ContinuousLinearMap.id ℝ Ambient) w)
    (smooth_neg (rank_fixed C r w x)) e e).1
  rw [angle_const,zero_add,h₁,h] at h₂
  have h₃ : (fun q => C.proj q x) = fun q => ContinuousLinearMap.id ℝ Ambient +
      -rankOne (field C.g x) (C.N q x) (C.N q x) := funext fun q => proj_rank C q x
  rw [delta,h₃,h₂]
  rfl

/-- On tangent vectors the projections turn into the normal direction. -/
theorem delta_proj_tangent (e : planeAt w) (a : Ambient) : delta C.proj w x e (C.proj w x a) =
    -(field C.g x (C.W w x e) (C.proj w x a) • C.N w x) := by
  rw [delta_proj C r,proj_normal C r,zero_smul,add_zero]

end Pointwise
end Curvature.Optical.InitialCap
