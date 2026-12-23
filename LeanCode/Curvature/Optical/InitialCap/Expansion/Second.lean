import Curvature.Optical.InitialCap.Expansion.FieldNorms

/-!
# Square integral bounds for the angular derivatives of the lapse and the torsion

For Lemma `st:fd096-3:expansion`. The tangential derivative of the angular derivative of the lapse
is controlled by the length whose square integral over every section is linear in the size. The
formula for the angular derivative of the torsion then bounds it in the same way.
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
open Sharp.Frame (Word)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

namespace Family
variable {ι : Type*} (F : Family ι)

/-! ## The tangential differential of a scalar -/

theorem length_ge (i : ι) (x a : Ambient) :
    ‖a‖ ≤ 2 * ((F.C i).phys (F.w i)).length x a := by
  have h := (F.elliptic i x a).1
  have hp : 0 ≤ field (F.C i).g x a a := le_trans (by positivity) h
  have hs : ((F.C i).phys (F.w i)).length x a ^ 2 = field (F.C i).g x a a := Real.sq_sqrt hp
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [mul_pow,hs]
  nlinarith [sq_nonneg ‖a‖]

theorem dP_dot (i : ι) (f : Ambient → ℝ) (x a : Ambient) :
    (F.C i).dP (F.w i) x f a = field (F.C i).g x
      ((F.C i).proj (F.w i) x (((F.C i).phys (F.w i)).grad f x)) a := by
  have hg (v : Ambient) : field (F.C i).g x (((F.C i).phys (F.w i)).grad f x) v =
      fderiv ℝ f x v :=
    ((F.C i).phys (F.w i)).gradient_pair (domain_all (F.C i) (F.r i) (F.w i) x) f v
  change fderiv ℝ f x ((F.C i).proj (F.w i) x a) = _
  rw [← hg,proj_apply,proj_apply,map_sub,map_smul,(field (F.C i).g x).map_sub,
    (field (F.C i).g x).map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
    dot_symm (F.C i) (F.r i) x _ ((F.C i).N (F.w i) x)]
  ring

theorem dP_le (i : ι) (f : Ambient → ℝ) (x : Ambient) :
    ‖(F.C i).dP (F.w i) x f‖ ≤ 4 * ((F.C i).phys (F.w i)).length x
      ((F.C i).proj (F.w i) x (((F.C i).phys (F.w i)).grad f x)) := by
  set q := (F.C i).proj (F.w i) x (((F.C i).phys (F.w i)).grad f x) with hq
  have hl : 0 ≤ ((F.C i).phys (F.w i)).length x q := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hl) fun a => ?_
  rw [F.dP_dot,← hq]
  refine ((field (F.C i).g x).le_opNorm₂ q a).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
  calc _ ≤ 2 * (2 * ((F.C i).phys (F.w i)).length x q) :=
        mul_le_mul (F.metric_bound i x) (F.length_ge i x q) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-! ## The angular derivative of the lapse -/

theorem dP_angle (i : ι) (x : Ambient) :
    (F.C i).dP (F.w i) x (fun y => delta (F.C i).b (F.w i) y (F.e i)) =
      ∑ a, ⟪frame (F.w i) a,F.e i⟫ •
        (F.C i).dP (F.w i) x (fun y => delta (F.C i).b (F.w i) y (frame (F.w i) a)) := by
  have hs (a : Fin 2) := (delta_smooth (bridge_smooth (F.C i) (F.r i)).1 (F.w i)
    (frame (F.w i) a)).differentiable (by simp) x
  have he : (fun y => delta (F.C i).b (F.w i) y (F.e i)) = fun y =>
      ∑ a, ⟪frame (F.w i) a,F.e i⟫ • delta (F.C i).b (F.w i) y (frame (F.w i) a) :=
    funext fun y => angle_expand _ _ _
  have hd : HasFDerivAt (fun y => ∑ a, ⟪frame (F.w i) a,F.e i⟫ •
      delta (F.C i).b (F.w i) y (frame (F.w i) a)) (∑ a, ⟪frame (F.w i) a,F.e i⟫ •
        fderiv ℝ (fun y => delta (F.C i).b (F.w i) y (frame (F.w i) a)) x) x :=
    HasFDerivAt.fun_sum fun a _ => (hs a).hasFDerivAt.fun_const_smul _
  rw [he,Slice.dP,hd.fderiv]
  ext v
  rw [ContinuousLinearMap.comp_apply,_root_.sum_apply,_root_.sum_apply]
  rfl

/-- The tangential differential of the angular derivative of the lapse. -/
theorem dP_lapse (i : ι) (x : Ambient) :
    ‖(F.C i).dP (F.w i) x (fun y => delta (F.C i).b (F.w i) y (F.e i))‖ ≤
      4 * (F.C i).lapseLength (F.w i) x := by
  have hc : ∑ a, ⟪frame (F.w i) a,F.e i⟫ ^ 2 ≤ 1 := by
    have h := (frame (F.w i)).sum_sq_norm_inner_right (F.e i)
    simp only [Real.norm_eq_abs,sq_abs] at h
    rw [h,F.unit i,one_pow]
  rw [F.dP_angle]
  refine (unit_combination _ _ hc).trans ?_
  rw [Slice.lapseLength,show (4:ℝ) = √(4^2) from (Real.sqrt_sq (by norm_num)).symm,
    ← Real.sqrt_mul (by positivity),Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.dP_le i _ x) 2

/-- Integrals over a section in graph coordinates. -/
theorem two_eq (i : ι) (φ : Ambient → ℝ) :
    (F.S i).two φ univ = eLpNorm (fun y => φ (F.Y i y)) 2 (F.P i).μ := by
  have hm := (EntireGraph.embedding (F.S i).orthogonal (F.S i).smooth).measurableEmbedding
  have hr : (F.P i).μ = EntireGraph.chartArea (F.S i).Q (F.C i).g (F.S i).f := by
    rw [Heat.Plane.Comparable.μ,EntireGraph.chartArea]
    congr 1
    funext y
    rw [Heat.Plane.Comparable.ρ,F.P_matrix]
    rfl
  rw [Section.two,Measure.restrict_univ,hr]
  exact hm.eLpNorm_map_measure

theorem lapse_two (i : ι) : eLpNorm (fun y => (F.C i).lapseLength (F.w i) (F.Y i y)) 2 volume ≤
    ENNReal.ofReal (2*(F.K*F.η i)) := by
  have h := F.trace i
  rw [F.two_eq] at h
  refine (Sharp.Frame.leaf_two (F.P i) _).2.trans ((mul_le_mul_right h _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (F.size_nonneg i))
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem delta_b_smooth (i : ι) :
    ContDiff ℝ ∞ (fun x => delta (F.C i).b (F.w i) x (F.e i)) :=
  delta_smooth (bridge_smooth (F.C i) (F.r i)).1 (F.w i) (F.e i)

theorem two_dPb : Two F.η (fun i y => (F.C i).dP (F.w i) (F.Y i y)
    (fun z => delta (F.C i).b (F.w i) z (F.e i))) := by
  refine ⟨fun i => ?_,4*(2*F.K),by linarith [F.K_nonneg],fun i => ?_⟩
  · exact ((((F.delta_b_smooth i).continuous_fderiv (by simp)).comp
      (F.Y_smooth i).continuous).clm_comp
        ((proj_smooth _ (F.r i) (F.w i)).continuous.comp (F.Y_smooth i).continuous))
  · have hs := scaled (c := 4) (by norm_num) (F.lapse_two i)
    refine (eLpNorm_mono_real fun y => (F.dP_lapse i (F.Y i y)).trans ?_).trans
      (hs.trans_eq (by congr 1; ring))
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

/-- The angular derivative of the lapse is linear in the size. -/
theorem delta_b_le (i : ι) (x : Ambient) :
    |delta (F.C i).b (F.w i) x (F.e i)| ≤ F.K * F.η i := by
  have h := (errors_split _ (F.r i) _ x (F.error i x)).1
  have hc : ∑ a, ⟪frame (F.w i) a,F.e i⟫ ^ 2 ≤ 1 := by
    have h := (frame (F.w i)).sum_sq_norm_inner_right (F.e i)
    simp only [Real.norm_eq_abs,sq_abs] at h
    rw [h,F.unit i,one_pow]
  have hs : delta (F.C i).b (F.w i) x (F.e i) = _ := angle_expand _ _ _
  rw [hs,← Real.norm_eq_abs]
  refine (unit_combination _ _ hc).trans (le_trans (le_of_eq ?_)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans h))
  rw [EuclideanSpace.norm_eq]
  rfl

theorem bdd_delta_b : Bdd (fun i y => delta (F.C i).b (F.w i) (F.Y i y) (F.e i)) :=
  ⟨fun i => (F.delta_b_smooth i).continuous.comp (F.Y_smooth i).continuous,1/16,by norm_num,
    fun i y => (F.delta_b_le i _).trans (F.small i)⟩

theorem coef_binv : Coef (fun i y => ((F.C i).b (F.w i) (F.Y i y))⁻¹) :=
  F.tame_b.coef.inv (c := 15/16) (by norm_num) fun i y =>
    (F.b_bounds i _).1.1.trans (le_abs_self _)

/-! ## The torsion -/

/-- The part of the angular derivative of the torsion with half order bounds. -/
theorem half_zeta_part {A : F.Normal} : Half F.η (fun i y =>
    (field (F.C i).k (F.Y i y) (F.V i y)).comp ((F.C i).proj (F.w i) (F.Y i y)) -
      (field (F.C i).k (F.Y i y) ((F.C i).N (F.w i) (F.Y i y)) ((F.C i).N (F.w i) (F.Y i y)) +
        ((F.C i).b (F.w i) (F.Y i y))⁻¹ *
          (F.C i).normal (F.w i) (F.Y i y) ((F.C i).b (F.w i))) • F.alpha i y) :=
  ((Half.apply' F.half_k F.coef_V).comp_op' F.coef_proj).sub
    ((F.half_kNN.add (Half.mul F.coef_binv (F.half_Nb A))).smul' F.coef_alpha)

variable {F} in
/-- The angular derivative of the torsion is square integrable. -/
theorem two_cZeta (A : F.Normal) :
    Two F.η (fun i y => (F.C i).cZeta (F.w i) (F.Y i y) (F.e i)) := by
  have hη := F.nonneg
  have h₁ := (F.half_zeta_part (A := A)).two hη
  have h₂ := Two.bilin (ContinuousLinearMap.lsmul ℝ ℝ) F.coef_binv.bdd F.two_dPb
  have h₃ := Two.bilin (ContinuousLinearMap.lsmul ℝ ℝ)
    (F.coef_binv.bdd.bilin (ContinuousLinearMap.mul ℝ ℝ) F.bdd_delta_b) (F.half_dlogb.two hη)
  refine ((h₁.add hη h₂).sub hη h₃).congr fun i y => ?_
  ext a
  refine (cZeta_eq (F.C i) (F.r i) (F.w i) (F.Y i y) (F.e i) a).trans ?_
  change _ = field (F.C i).k (F.Y i y) (F.V i y) ((F.C i).proj (F.w i) (F.Y i y) a) -
      (field (F.C i).k (F.Y i y) ((F.C i).N (F.w i) (F.Y i y)) ((F.C i).N (F.w i) (F.Y i y)) +
        ((F.C i).b (F.w i) (F.Y i y))⁻¹ * (F.C i).normal (F.w i) (F.Y i y) ((F.C i).b (F.w i))) *
        field (F.C i).g (F.Y i y) (F.V i y) ((F.C i).proj (F.w i) (F.Y i y) a) +
      ((F.C i).b (F.w i) (F.Y i y))⁻¹ * (F.C i).dP (F.w i) (F.Y i y)
        (fun z => delta (F.C i).b (F.w i) z (F.e i)) a -
      ((F.C i).b (F.w i) (F.Y i y))⁻¹ * delta (F.C i).b (F.w i) (F.Y i y) (F.e i) *
        (F.C i).dlogb (F.w i) (F.Y i y) a
  rw [show (F.C i).W (F.w i) (F.Y i y) (F.e i) = F.V i y from rfl]
  ring

/-! ## Area norms -/

/-- All components of a family of tensors are square integrable, linearly in the size. -/
def TwoTensor {q : ℕ} (G : ∀ _ : ι, Bootstrap.Field q) : Prop :=
  ∀ w : Word (0+q), Two F.η (fun i y => (F.leaf i).list (G i) y w)

theorem two_covector {α : ι → Ambient → Ambient →L[ℝ] ℝ}
    (h : Two F.η (fun i y => α i (F.Y i y))) :
    F.TwoTensor fun i => (F.S i).covector (α i) :=
  fun w => (h.apply' (F.tame_tangent (w 0)).coef.bdd).congr
    fun i y => F.list_covector i (α i) y w

variable {F} {q : ℕ} {G : ∀ _ : ι, Bootstrap.Field q}

theorem TwoTensor.area (h : F.TwoTensor G) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i,
    areaNorm (F.P i) 2 (G i) ≤ ENNReal.ofReal (A * F.η i) := by
  choose B hB hb using fun w => (h w).bound
  refine ⟨2*∑ w, B w,mul_nonneg (by norm_num) (Finset.sum_nonneg fun w _ => hB w),fun i => ?_⟩
  have hl := entries_lp (f := (F.leaf i).list (G i)) (fun w => mul_nonneg (hB w) (F.nonneg i))
    (fun w => (h w).cont i) (r := 2) (by norm_num) (fun w => hb w i)
  refine (area_le (F.P i) 2 (G i) hl).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Finset.sum_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun w _ => hB w)) (F.nonneg i)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num :
    1/(2:ℝ≥0∞).toReal ≤ (1:ℝ))).trans_eq (Real.rpow_one 2)

end Family
end Curvature.Optical.InitialCap
