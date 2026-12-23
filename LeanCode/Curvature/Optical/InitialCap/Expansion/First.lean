import Curvature.Optical.InitialCap.Expansion.Angle
import Curvature.Optical.InitialCap.Expansion.Plane
import Curvature.Optical.InitialCap.Expansion.Square

/-!
# Half order bounds for the first order cap fields

Step 1 of Lemma `st:fd096-3:expansion`. On a uniform family of cap sections the null form, the
restricted second form, the torsions, the accelerations, the tangential derivatives of the lapses,
the trace, and the angular derivative of the null form have half order bounds that are linear in
the size. The angular derivative of the normal is a coefficient with half order derivative.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Sharp (X)
open CapArea (frame)
open SelectedCartesian (dTheta)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The angular derivative in the round frame. -/
theorem angle_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Sphere → E)
    (w : Sphere) (e : planeAt w) :
    AngularChain.d z w e = ∑ i, ⟪frame w i,e⟫ • AngularChain.d z w (frame w i) := by
  have hb := congrArg (fun q : planeAt w => q.val) ((frame w).sum_repr e)
  simp only [OrthonormalBasis.repr_apply_apply,Submodule.coe_sum,Submodule.coe_smul] at hb
  conv_lhs => rw [AngularChain.d,← hb,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

namespace Family
variable {ι : Type*} (F : Family ι)

/-! ## The connection and the normal -/

theorem half_Gamma : Half F.η (fun i y => ((F.C i).phys (F.w i)).Γ (F.Y i y)) :=
  (Half.christoffel F.coef_R F.half_dG).congr fun _ _ => rfl

theorem half_DN : Half F.η (fun i y => (F.C i).DN (F.w i) (F.Y i y)) :=
  (F.half_dN.add (Half.apply' F.half_Gamma.flip F.coef_N)).congr fun _ _ => rfl

theorem coef_proj : Coef (fun i y => (F.C i).proj (F.w i) (F.Y i y)) :=
  (Coef.sub (Coef.const (v := fun _ : ι => ContinuousLinearMap.id ℝ Ambient)
    ⟨1,fun _ => ContinuousLinearMap.norm_id_le⟩) (F.coef_flat.rank F.coef_N)).congr fun _ _ => rfl

theorem half_theta : Half F.η (fun i y => (F.C i).theta (F.w i) (F.Y i y)) := by
  refine (Half.mix_first F.coef_G (F.half_DN.comp_op' F.coef_proj) F.coef_proj).neg.congr
    fun i y => ?_
  ext a b
  exact theta_eq (F.C i) (F.r i) (F.w i) (F.Y i y) a b

/-! ## The first order fields -/

theorem half_kP : Half F.η (fun i y => (F.C i).kP (F.w i) (F.Y i y)) := F.half_k.pull F.coef_proj

theorem half_chi : Half F.η (fun i y => (F.C i).chi (F.w i) (F.Y i y)) :=
  F.half_theta.neg.sub F.half_kP

theorem half_kN : Half F.η (fun i y => field (F.C i).k (F.Y i y) ((F.C i).N (F.w i) (F.Y i y))) :=
  Half.apply' F.half_k F.coef_N

theorem half_kappa : Half F.η (fun i y => (F.C i).kappa (F.w i) (F.Y i y)) :=
  F.half_kN.comp_op' F.coef_proj

theorem half_dlogb : Half F.η (fun i y => (F.C i).dlogb (F.w i) (F.Y i y)) := by
  refine ((Half.apply F.coef_G (Half.apply' F.half_DN F.coef_N)).comp_op' F.coef_proj).neg.congr
    fun i y => ?_
  ext a
  exact dlogb_eq (F.C i) (F.r i) (F.w i) (F.Y i y) a

theorem half_zeta : Half F.η (fun i y => (F.C i).zeta (F.w i) (F.Y i y)) :=
  F.half_kappa.add F.half_dlogb

/-- The logarithmic derivative of the ambient lapse. -/
theorem half_dlogn : Half F.η
    (fun i y => fderiv ℝ (fun z => Real.log ((F.C i).n z)) (F.Y i y)) := by
  refine (Half.smul F.coef_ninv F.half_dn).congr fun i y => ?_
  exact fderiv.log ((F.C i).lapse.differentiable (by simp) _) ((F.C i).positive _).ne'

theorem half_kappaBar : Half F.η (fun i y => (F.C i).kappaBar (F.w i) (F.Y i y)) :=
  F.half_kappa.sub (F.half_dlogn.comp_op' F.coef_proj)

theorem half_kNN : Half F.η (fun i y => field (F.C i).k (F.Y i y)
    ((F.C i).N (F.w i) (F.Y i y)) ((F.C i).N (F.w i) (F.Y i y))) :=
  Half.apply' F.half_kN F.coef_N

theorem half_nlogn : Half F.η (fun i y => (F.C i).normal (F.w i) (F.Y i y)
    (fun z => Real.log ((F.C i).n z))) :=
  Half.apply' F.half_dlogn F.coef_N

theorem half_d : Half F.η (fun i y => (F.C i).d (F.w i) (F.Y i y)) := F.half_kNN.sub F.half_nlogn

theorem half_nu : Half F.η (fun i y => (F.C i).nu (F.w i) (F.Y i y)) := F.half_kNN.add F.half_nlogn

theorem half_nd : Half F.η (fun i y => (F.C i).n (F.Y i y) * (F.C i).d (F.w i) (F.Y i y)) :=
  Half.mul F.coef_n F.half_d

theorem half_tau : Half F.η (fun i y => (F.C i).tau (F.w i) (F.Y i y)) :=
  ((Half.comp_op F.coef_R F.half_chi).clm (Chart.traceL (E := Ambient))).congr fun _ _ => rfl

/-- The frame of the plane and the normal. -/
def triad (i : ι) (y : X) (a : Fin 3) : Ambient :=
  ![(F.S i).tangent (F.C i).g 0 y,(F.S i).tangent (F.C i).g 1 y,(F.C i).N (F.w i) (F.Y i y)] a

theorem coef_triad (a : Fin 3) : Coef (fun i y => F.triad i y a) := by
  fin_cases a
  exacts [(F.tame_tangent 0).coef,(F.tame_tangent 1).coef,F.coef_N]

/-- The nine components of the second form on the adapted frame. -/
theorem half_adapted (a b : Fin 3) : Half F.η
    (fun i y => field (F.C i).k (F.Y i y) (F.triad i y a) (F.triad i y b)) :=
  Half.apply' (Half.apply' F.half_k (F.coef_triad a)) (F.coef_triad b)

/-! ## The lapse of the optical function -/

theorem tangent_normal (i : ι) (y z : X) : field (F.C i).g (F.Y i y)
    ((F.C i).N (F.w i) (F.Y i y)) (fderiv ℝ (F.Y i) y z) = 0 := by
  have hs := (F.S i).slope_identity (F.C i).seed y z
  have ht : fderiv ℝ (F.Y i) y z = _ := (F.S i).X_fderiv y z
  rw [F.flat_eq,ht,map_add,map_smul,smul_eq_mul]
  change -((F.C i).b (F.w i) (F.Y i y) * (Dx (F.C i).u (F.w i) ((F.S i).X y) ((F.S i).L z).val +
    fderiv ℝ (F.S i).f y z * Dx (F.C i).u (F.w i) ((F.S i).X y) (F.w i).val)) = 0
  rw [hs,mul_zero,neg_zero]

theorem proj_tangent (i : ι) (y : X) :
    ((F.C i).proj (F.w i) (F.Y i y)).comp (fderiv ℝ (F.Y i) y) = fderiv ℝ (F.Y i) y := by
  ext1 z
  change (F.C i).proj (F.w i) (F.Y i y) (fderiv ℝ (F.Y i) y z) = _
  rw [proj_apply,F.tangent_normal,zero_smul,sub_zero]

theorem b_bounds (i : ι) (x : Ambient) : (F.C i).b (F.w i) x ∈ Icc (15/16:ℝ) (17/16) ∧
    |(F.C i).b (F.w i) x - 1| ≤ F.K * F.η i := by
  have h := (errors_split _ (F.r i) _ x (F.error i x)).1
  have h' := (le_add_of_nonneg_right (norm_nonneg _)).trans h
  have hs := abs_le.mp (h'.trans (F.small i))
  exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,h'⟩

theorem logb_smooth (i : ι) : ContDiff ℝ ∞ (fun x => Real.log ((F.C i).b (F.w i) x)) :=
  level_smooth (J := fun q y => Real.log ((F.C i).b q y)) (logb_joint (F.C i) (F.r i)) (F.w i)

theorem logb_fderiv (i : ι) (y : X) :
    fderiv ℝ (fun y => Real.log ((F.C i).b (F.w i) (F.Y i y))) y =
      ((F.C i).dlogb (F.w i) (F.Y i y)).comp (fderiv ℝ (F.Y i) y) := by
  have h := (((F.logb_smooth i).differentiable (by simp) (F.Y i y)).hasFDerivAt.comp y
    ((F.Y_smooth i).differentiable (by simp) y).hasFDerivAt).fderiv
  refine h.trans ?_
  conv_lhs => rw [← F.proj_tangent i y]
  rfl

theorem tame_logb : Tame F.η (fun i y => Real.log ((F.C i).b (F.w i) (F.Y i y))) := by
  refine Tame.of_half (fun i => (F.logb_smooth i).comp (F.Y_smooth i)) ⟨2,fun i y => ?_⟩ F.nonneg
    F.size_bound ((F.half_dlogb.comp_op' F.coef_T).congr F.logb_fderiv)
  have h := log_le _ (F.r i) (F.w i) (F.Y i y) (F.error i _) ((F.small i).trans (by norm_num))
  have hp : 0 ≤ (F.C i).logLength (F.w i) (F.Y i y) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs]
  linarith [F.small i]

theorem tame_b : Tame F.η (fun i y => (F.C i).b (F.w i) (F.Y i y)) := by
  have h := Tame.comp_all Real.contDiff_exp F.tame_logb
  have he : (fun i y => (F.C i).b (F.w i) (F.Y i y)) = fun i y =>
      Real.exp (Real.log ((F.C i).b (F.w i) (F.Y i y))) :=
    funext fun i => funext fun y => (Real.exp_log (b_pos _ (F.r i) _ _)).symm
  rw [he]
  exact h

/-! ## Angular derivatives -/

theorem dTheta_smooth (i : ι) : ContDiff ℝ ∞ (dTheta (F.r i) (F.w i)) :=
  (contDiff_piLp 2).mpr fun q => delta_smooth
    (J := fun z x => (F.r i).theta z x (axis q.2.1) (axis q.2.2))
    (joint (J := fun z x => (F.r i).theta z x (axis q.2.1) (axis q.2.2))
      fun w x => SelectedCartesian.radial_theta (F.r i) w x _ _) (F.w i) (frame (F.w i) q.1)

/-- The angular derivative of the leaf form. -/
theorem half_dtheta : Half F.η
    (fun i y => delta (F.C i).theta (F.w i) (F.Y i y) (F.e i)) := by
  have hr := F.restrict (a := fun i => dTheta (F.r i) (F.w i)) F.dTheta_smooth F.dtheta
  refine Half.form fun j k => ?_
  have hs : Half F.η (fun i y => ∑ a : Fin 2, ⟪frame (F.w i) a,F.e i⟫ *
      dTheta (F.r i) (F.w i) (F.Y i y) (a,j,k)) := by
    refine Half.sum fun a _ => Half.mul (Coef.const (v := fun i => ⟪frame (F.w i) a,F.e i⟫)
      ⟨1,fun i => ?_⟩) (hr.clm (EuclideanSpace.proj (a,j,k)))
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [(frame (F.w i)).norm_eq_one,F.unit i,one_mul]
  refine hs.congr fun i y => ?_
  have hm := (angle_map ((ContinuousLinearMap.apply ℝ ℝ (axis k)).comp
    (ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) (axis j)))
      (fixed_smooth (theta_joint (F.C i) (F.r i)) (F.Y i y) (F.w i)) (F.e i) (F.e i)).1
  refine hm.symm.trans ?_
  rw [angle_expand]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : (fun q => (ContinuousLinearMap.apply ℝ ℝ (axis k)).comp
      (ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) (axis j)) ((F.C i).theta q (F.Y i y))) =
      fun q => (F.r i).theta q (F.Y i y) (axis j) (axis k) := funext fun q =>
    congrArg (fun T : Chart.Form Ambient => T (axis j) (axis k)) (bridge_theta _ (F.r i) _ _)
  rw [he]
  rfl

/-- The angular derivative of the normal on the sections. -/
def V (i : ι) (y : X) : Ambient := (F.C i).W (F.w i) (F.Y i y) (F.e i)

theorem V_near (i : ι) (y : X) : ‖F.V i y + (F.e i).val‖ ≤ F.K * F.η i :=
  (first_le _ (F.r i) (F.w i) (F.Y i y) (F.e i) (F.unit i)).trans
    (errors_split _ (F.r i) _ _ (F.error i _)).2.2.2.1

theorem V_bound (i : ι) (y : X) : ‖F.V i y‖ ≤ 2 := by
  have h := norm_sub_le (F.V i y + (F.e i).val) (F.e i).val
  rw [add_sub_cancel_right,Submodule.norm_coe,F.unit i] at h
  linarith [F.V_near i y,F.small i]

/-- The covector `g(W,·)` on tangent vectors. -/
def alpha (i : ι) (y : X) : Ambient →L[ℝ] ℝ :=
  (field (F.C i).g (F.Y i y) (F.V i y)).comp ((F.C i).proj (F.w i) (F.Y i y))

/-- The covariant derivative on tangent vectors, lowered by the metric. -/
def lowered (i : ι) (y : X) : Chart.Form Ambient :=
  -pull (delta (F.C i).theta (F.w i) (F.Y i y) (F.e i)) ((F.C i).proj (F.w i) (F.Y i y)) -
    (F.alpha i y).smulRight ((F.C i).dlogb (F.w i) (F.Y i y)) -
    ((field (F.C i).g (F.Y i y) (F.V i y)).comp (((F.C i).DN (F.w i) (F.Y i y)).comp
      ((F.C i).proj (F.w i) (F.Y i y)))).smulRight
        (field (F.C i).g (F.Y i y) ((F.C i).N (F.w i) (F.Y i y)))

theorem lowered_apply (i : ι) (y : X) (a c : Ambient) : F.lowered i y a c =
    -delta (F.C i).theta (F.w i) (F.Y i y) (F.e i) ((F.C i).proj (F.w i) (F.Y i y) a)
        ((F.C i).proj (F.w i) (F.Y i y) c) -
      F.alpha i y a * (F.C i).dlogb (F.w i) (F.Y i y) c -
      field (F.C i).g (F.Y i y) (F.V i y) ((F.C i).DN (F.w i) (F.Y i y)
        ((F.C i).proj (F.w i) (F.Y i y) a)) *
          field (F.C i).g (F.Y i y) ((F.C i).N (F.w i) (F.Y i y)) c := rfl

theorem DW_form (i : ι) (y : X) (a c : Ambient) :
    field (F.C i).g (F.Y i y) ((F.C i).DW (F.w i) (F.Y i y) (F.e i)
      ((F.C i).proj (F.w i) (F.Y i y) a)) c = F.lowered i y a c := by
  rw [DW_eq _ (F.r i),lowered_apply,
    mul_comm (field (F.C i).g (F.Y i y) ((F.C i).N (F.w i) (F.Y i y)) c)]
  rfl

theorem inverse_apply (i : ι) (x a : Ambient) :
    (field (F.C i).g x).inverse (field (F.C i).g x a) = a := by
  obtain ⟨L,hL⟩ := ((F.C i).phys (F.w i)).invertible (domain_all _ (F.r i) (F.w i) x)
  have hl : field (F.C i).g x = L := hL.symm
  rw [hl,ContinuousLinearMap.inverse_equiv]
  exact L.symm_apply_apply a

/-- The covariant part of the derivative of `V`. -/
def covariant (i : ι) (y : X) : X →L[ℝ] Ambient :=
  ((field (F.C i).g (F.Y i y)).inverse.comp (F.lowered i y)).comp (fderiv ℝ (F.Y i) y)

/-- The connection part of the derivative of `V`. -/
def bend (i : ι) (y : X) : X →L[ℝ] Ambient :=
  ((((F.C i).phys (F.w i)).Γ (F.Y i y)).flip (F.V i y)).comp (fderiv ℝ (F.Y i) y)

theorem covariant_apply (i : ι) (y z : X) : F.covariant i y z =
    (field (F.C i).g (F.Y i y)).inverse (F.lowered i y (fderiv ℝ (F.Y i) y z)) := rfl

theorem bend_apply (i : ι) (y z : X) : F.bend i y z =
    ((F.C i).phys (F.w i)).Γ (F.Y i y) (fderiv ℝ (F.Y i) y z) (F.V i y) := rfl

theorem V_fderiv (i : ι) (y : X) : fderiv ℝ (F.V i) y = F.covariant i y - F.bend i y := by
  have hc := ((W_smooth _ (F.r i) (F.w i) (F.e i)).differentiable (by simp) (F.Y i y)).hasFDerivAt
    |>.comp y ((F.Y_smooth i).differentiable (by simp) y).hasFDerivAt
  refine hc.fderiv.trans ?_
  ext1 z
  have ht : (F.C i).proj (F.w i) (F.Y i y) (fderiv ℝ (F.Y i) y z) = fderiv ℝ (F.Y i) y z :=
    DFunLike.congr_fun (F.proj_tangent i y) z
  have hd : (F.C i).DW (F.w i) (F.Y i y) (F.e i) (fderiv ℝ (F.Y i) y z) = F.covariant i y z := by
    rw [covariant_apply,← F.inverse_apply i (F.Y i y)
      ((F.C i).DW (F.w i) (F.Y i y) (F.e i) (fderiv ℝ (F.Y i) y z))]
    refine congrArg _ (ContinuousLinearMap.ext fun c => ?_)
    have h := F.DW_form i y (fderiv ℝ (F.Y i) y z) c
    rwa [ht] at h
  have hn : (F.C i).DW (F.w i) (F.Y i y) (F.e i) (fderiv ℝ (F.Y i) y z) =
      fderiv ℝ (fun x => (F.C i).W (F.w i) x (F.e i)) (F.Y i y) (fderiv ℝ (F.Y i) y z) +
        ((F.C i).phys (F.w i)).Γ (F.Y i y) (fderiv ℝ (F.Y i) y z) (F.V i y) :=
    ((F.C i).phys (F.w i)).nabla_apply _ _ _
  rw [_root_.sub_apply,bend_apply,← hd,hn,add_sub_cancel_right]
  rfl

theorem V_smooth (i : ι) : ContDiff ℝ ∞ (F.V i) :=
  (W_smooth _ (F.r i) (F.w i) (F.e i)).comp (F.Y_smooth i)

theorem coef_V : Coef F.V := by
  have hV : Bdd F.V := ⟨fun i => (F.V_smooth i).continuous,2,by norm_num,F.V_bound⟩
  have hη := F.nonneg
  have hG := F.coef_G.bdd.apply hV
  have ha : Bdd F.alpha := hG.comp_op F.coef_proj.bdd
  have h₁ := ((F.half_dtheta.pull F.coef_proj).neg.two hη).sub hη
    (Two.rank' ha (F.half_dlogb.two hη))
  have h₂ := h₁.sub hη (Two.rank (Two.comp_op hG ((F.half_DN.comp_op' F.coef_proj).two hη))
    F.coef_flat.bdd)
  have h₃ : Two F.η F.covariant := (Two.comp_op F.coef_R.bdd h₂).comp_op' F.coef_T.bdd
  have h₄ : Two F.η F.bend :=
    (Two.apply' (F.half_Gamma.flip.two hη) hV).comp_op' F.coef_T.bdd
  exact Coef.of_two F.V_smooth ⟨2,F.V_bound⟩ F.size_bound ((h₃.sub hη h₄).congr F.V_fderiv)

theorem coef_alpha : Coef F.alpha := (F.coef_G.apply F.coef_V).comp_op F.coef_proj

theorem half_lowered : Half F.η F.lowered :=
  ((F.half_dtheta.pull F.coef_proj).neg.sub (Half.rank' F.coef_alpha F.half_dlogb)).sub
    (Half.rank (Half.comp_op (F.coef_G.apply F.coef_V) (F.half_DN.comp_op' F.coef_proj))
      F.coef_flat)

theorem half_covariant : Half F.η F.covariant :=
  (Half.comp_op F.coef_R F.half_lowered).comp_op' F.coef_T

theorem half_bend : Half F.η F.bend :=
  (Half.apply' F.half_Gamma.flip F.coef_V).comp_op' F.coef_T

/-- The angular derivative of the normal is a coefficient with half order derivative. -/
theorem tame_V : Tame F.η F.V := ⟨F.coef_V,(F.half_covariant.sub F.half_bend).congr F.V_fderiv⟩

/-- The angular derivative of the null form on tangent vectors. -/
theorem half_cChi : Half F.η (fun i y => (F.C i).cChi (F.w i) (F.Y i y) (F.e i)) := by
  have h₁ := (F.half_dtheta.pull F.coef_proj).neg
  have h₂ := Half.rank' F.coef_alpha F.half_kappa
  have h₃ := Half.rank ((Half.apply' F.half_k.flip F.coef_N).comp_op' F.coef_proj) F.coef_alpha
  refine ((h₁.add h₂).add h₃).congr fun i y => ?_
  ext a b
  refine (cChi_eq (F.C i) (F.r i) (F.w i) (F.Y i y) (F.e i) a b).trans ?_
  rw [mul_comm (field (F.C i).g (F.Y i y) ((F.C i).W (F.w i) (F.Y i y) (F.e i))
    ((F.C i).proj (F.w i) (F.Y i y) b))]
  rfl

/-- The intrinsic derivative of the angular derivative of the normal, lowered by the metric. -/
theorem half_DW : Half F.η (fun i y => mix (field (F.C i).g (F.Y i y))
    (((F.C i).DW (F.w i) (F.Y i y) (F.e i)).comp ((F.C i).proj (F.w i) (F.Y i y)))
      ((F.C i).proj (F.w i) (F.Y i y))) := by
  have h₁ := (F.half_dtheta.pull F.coef_proj).neg
  have h₂ := Half.rank' F.coef_alpha F.half_dlogb
  refine (h₁.sub h₂).congr fun i y => ?_
  ext a b
  have h := delta_theta (F.C i) (F.r i) (F.w i) (F.Y i y) (F.e i) a b
  change field (F.C i).g (F.Y i y) ((F.C i).DW (F.w i) (F.Y i y) (F.e i)
    ((F.C i).proj (F.w i) (F.Y i y) a)) ((F.C i).proj (F.w i) (F.Y i y) b) =
    -delta (F.C i).theta (F.w i) (F.Y i y) (F.e i) ((F.C i).proj (F.w i) (F.Y i y) a)
      ((F.C i).proj (F.w i) (F.Y i y) b) -
      field (F.C i).g (F.Y i y) ((F.C i).W (F.w i) (F.Y i y) (F.e i))
        ((F.C i).proj (F.w i) (F.Y i y) a) * (F.C i).dlogb (F.w i) (F.Y i y) b
  rw [h]
  ring

end Family
end Curvature.Optical.InitialCap
