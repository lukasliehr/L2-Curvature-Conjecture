import Curvature.Restart.Completed.Covectors

/-!
# Metric compatibility for covectors in coordinates

For `st:fm160-1:weak-calculus`. The covariant derivative of a covector with partial
derivatives `P` is `P - UΓ`. The derivative of the inverse matrix, written with the
Christoffel coefficients, gives `d⟨U,U⟩ = 2⟨∇U,U⟩` without choosing a frame. Hence the
regularized length of a differentiable covector has the stated derivative.
-/

open Module Set
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form gram IsMetricOn christoffel)
open Sobolev (Domain axis)

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : Domain d → Form (Domain d)} {O : Set (Domain d)} {x : Domain d}
    {U : Domain d → Domain d →L[ℝ] F} {P : Domain d → Domain d →L[ℝ] Domain d →L[ℝ] F}

/-- A smooth positive metric on an open set of `ℝᵈ`. -/
structure IsPositiveOn (g : Domain d → Form (Domain d)) (O : Set (Domain d)) : Prop
    extends IsMetricOn g O where
  positive : ∀ x ∈ O, ∀ v ≠ 0, 0 < g x v v

theorem IsPositiveOn.form (hg : IsPositiveOn g O) (hx : x ∈ O) : Positive (g x) :=
  ⟨hg.symm x hx,hg.positive x hx⟩

/-- A smooth symmetric positive definite form is automatically invertible. -/
theorem isPositiveOn_of (hO : IsOpen O) (hs : ContDiffOn ℝ ∞ g O)
    (hy : ∀ x ∈ O, ∀ u v, g x u v = g x v u) (hp : ∀ x ∈ O, ∀ v ≠ 0, 0 < g x v v) :
    IsPositiveOn g O := by
  refine ⟨⟨hO,hs,hy,fun x hx => ?_⟩,hp⟩
  have hi : Function.Injective (g x) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    by_contra h
    exact (hp x hx v h).ne' (by rw [hv]; rfl)
  have hd : finrank ℝ (Domain d) = finrank ℝ (Domain d →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Domain d) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := Domain d)).symm
  let e := LinearEquiv.ofInjectiveOfFinrankEq (g x : Domain d →ₗ[ℝ] _) hi hd
  exact ⟨e.toContinuousLinearEquiv,ContinuousLinearMap.ext fun v => rfl⟩

/-- The covariant derivative of a covector with coordinate derivatives `P`. -/
def covariant (g : Domain d → Form (Domain d)) (U : Domain d → Domain d →L[ℝ] F)
    (P : Domain d → Domain d →L[ℝ] Domain d →L[ℝ] F) (x : Domain d) :
    Domain d →L[ℝ] Domain d →L[ℝ] F :=
  P x - (ContinuousLinearMap.compL ℝ (Domain d) (Domain d) F (U x)).comp (christoffel g x)

theorem covariant_apply (v : Domain d) :
    covariant g U P x v = P x v - (U x).comp (christoffel g x v) := rfl

theorem covariant_entry (v w : Domain d) :
    covariant g U P x v w = P x v w - U x (christoffel g x v w) := rfl

section Metric

variable (hg : IsMetricOn g O) (hx : x ∈ O)
include hg hx

/-- The derivative of the inverse matrix in terms of the connection. -/
theorem inv_deriv (v : Domain d) (i j : Fin d) :
    fderiv ℝ (fun y => inv (g y) i j) x v =
      -(∑ a, inv (g x) i a * christoffel g x v (axis a) j +
        ∑ a, inv (g x) j a * christoffel g x v (axis a) i) := by
  have hd := (hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hc (w : Domain d) (k : Fin d) :
      w k = ∑ c, inv (g x) k c * g x w (axis c) := by
    have h := hg.coord_inverse_gram hx (axes d) w k
    simp only [axes_apply] at h
    exact h
  have hm (a c : Fin d) : fderiv ℝ (fun y => g y (axes d a) (axes d c)) x v =
      g x (christoffel g x v (axis a)) (axis c) + g x (christoffel g x v (axis c)) (axis a) := by
    rw [axes_apply,axes_apply,
      (Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hd.hasFDerivAt (axis a)) (axis c)).fderiv,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.flip_apply,
      hg.compatible hx,hg.symm x hx (axis a)]
  refine (hg.inverse_entry_deriv hx (axes d) v i j).trans (congrArg Neg.neg ?_)
  simp_rw [hm,mul_add,Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc (christoffel g x v (axis a)) j,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hc (christoffel g x v (axis c)) i,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change inv (g x) i a * inv (g x) j c * _ = _
    ring

omit hx in
theorem smooth_inv (i j : Fin d) : ContDiffOn ℝ ∞ (fun y => inv (g y) i j) O :=
  hg.smooth_inverse_entry (axes d) i j

theorem pair_hasFDeriv {W : Domain d → Domain d →L[ℝ] F} (hU : DifferentiableAt ℝ U x)
    (hW : DifferentiableAt ℝ W x) (v : Domain d) :
    DifferentiableAt ℝ (fun y => pair (g y) (U y) (W y)) x ∧
    fderiv ℝ (fun y => pair (g y) (U y) (W y)) x v =
      ∑ i, ∑ j, (fderiv ℝ (fun y => inv (g y) i j) x v * ⟪U x (axis i),W x (axis j)⟫ +
        inv (g x) i j * (⟪U x (axis i),fderiv ℝ W x v (axis j)⟫ +
          ⟪fderiv ℝ U x v (axis i),W x (axis j)⟫)) := by
  have h₁ (i j : Fin d) : DifferentiableAt ℝ (fun y => inv (g y) i j) x :=
    ((smooth_inv hg i j).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h₂ (i : Fin d) := Chart.hasFDerivAt_eval hU.hasFDerivAt (axis i)
  have h₃ (i : Fin d) := Chart.hasFDerivAt_eval hW.hasFDerivAt (axis i)
  have h₄ (i j : Fin d) := (h₁ i j).hasFDerivAt.mul ((h₂ i).inner ℝ (h₃ j))
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => h₄ i j
  have he : (fun y => pair (g y) (U y) (W y)) = fun y => ∑ i, ∑ j,
      ((fun y => inv (g y) i j) * fun y => ⟪U y (axis i),W y (axis j)⟫) y := rfl
  rw [he]
  refine ⟨h.differentiableAt,?_⟩
  rw [h.fderiv]
  simp only [sum_apply,add_apply,smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm]
  congr 1
  exact mul_comm _ _

end Metric

/-- Metric compatibility for a covector: `d⟨U,U⟩ = 2⟨∇U,U⟩`. -/
theorem pair_deriv (hg : IsPositiveOn g O) (hx : x ∈ O) (hU : DifferentiableAt ℝ U x)
    (v : Domain d) :
    fderiv ℝ (fun y => pair (g y) (U y) (U y)) x v =
      2 * pair (g x) (covariant g U (fderiv ℝ U) x v) (U x) := by
  have hs := (hg.form hx).inv_symm
  have hΓ (i : Fin d) : ∑ j, ∑ a, inv (g x) i a * christoffel g x v (axis a) j *
      ⟪U x (axis i),U x (axis j)⟫ =
        ∑ a, inv (g x) i a * ⟪U x (axis i),U x (christoffel g x v (axis a))⟫ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [apply_eq_sum (U x) (christoffel g x v (axis a)),inner_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right,mul_assoc]
  rw [(pair_hasFDeriv hg.toIsMetricOn hx hU hU v).2]
  simp_rw [inv_deriv hg.toIsMetricOn hx,mul_add,Finset.sum_add_distrib,neg_mul,add_mul,
    Finset.sum_mul,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  have h₁ : ∑ i, ∑ j, ∑ a, inv (g x) i a * christoffel g x v (axis a) j *
      ⟪U x (axis i),U x (axis j)⟫ =
        pair (g x) ((U x).comp (christoffel g x v)) (U x) := by
    simp_rw [hΓ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i,real_inner_comm]
    rfl
  have h₂ : ∑ i, ∑ j, ∑ a, inv (g x) j a * christoffel g x v (axis a) i *
      ⟪U x (axis i),U x (axis j)⟫ =
        pair (g x) ((U x).comp (christoffel g x v)) (U x) := by
    rw [Finset.sum_comm,← h₁]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun a _ => by rw [real_inner_comm]
  have h₃ : ∑ i, ∑ j, inv (g x) i j * ⟪U x (axis i),fderiv ℝ U x v (axis j)⟫ =
      pair (g x) (fderiv ℝ U x v) (U x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i,real_inner_comm]
  have h₄ : pair (g x) (covariant g U (fderiv ℝ U) x v) (U x) =
      pair (g x) (fderiv ℝ U x v) (U x) -
        pair (g x) ((U x).comp (christoffel g x v)) (U x) := by
    simp_rw [pair,covariant_apply,sub_apply,inner_sub_left,mul_sub,Finset.sum_sub_distrib]
  have h₅ : ∑ i, ∑ j, inv (g x) i j * ⟪fderiv ℝ U x v (axis i),U x (axis j)⟫ =
      pair (g x) (fderiv ℝ U x v) (U x) := rfl
  rw [h₁,h₂,h₃,h₄,h₅]
  ring

/-- The regularized length `(|U|² + δ²)^{1/2} - δ`. For `δ = 0` it is the length. -/
def regular (g : Domain d → Form (Domain d)) (δ : ℝ) (U : Domain d → Domain d →L[ℝ] F)
    (x : Domain d) : ℝ := √(pair (g x) (U x) (U x) + δ ^ 2) - δ

theorem regular_zero : regular g 0 U = fun x => length (g x) (U x) := by
  funext x
  simp [regular,length]

/-- The range of the regularized length. -/
theorem regular_range {δ : ℝ} (hδ : 0 ≤ δ) (hB : Positive (g x)) :
    regular g δ U x ∈ Icc 0 (length (g x) (U x)) := by
  have hp := hB.pair_nonneg (U x)
  refine ⟨sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hp)),
    sub_le_iff_le_add.mpr (Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) hδ,?_⟩)⟩
  have h := hB.length_sq (U x)
  nlinarith [mul_nonneg (Real.sqrt_nonneg (pair (g x) (U x) (U x))) hδ,
    show length (g x) (U x) = √(pair (g x) (U x) (U x)) from rfl]

/-- The regularized length is nonexpansive in the metric length. -/
theorem regular_sub_le {δ : ℝ} (hB : Positive (g x)) (W : Domain d → Domain d →L[ℝ] F) :
    |regular g δ U x - regular g δ W x| ≤ length (g x) (U x - W x) := by
  refine le_trans ?_ (hB.abs_length_sub_le (U x) (W x))
  have h₁ := hB.length_sq (U x)
  have h₂ := hB.length_sq (W x)
  have hU : 0 ≤ length (g x) (U x) := Real.sqrt_nonneg _
  have hW : 0 ≤ length (g x) (W x) := Real.sqrt_nonneg _
  rw [regular,regular,sub_sub_sub_cancel_right,← h₁,← h₂]
  generalize length (g x) (U x) = a at *
  generalize length (g x) (W x) = b at *
  have hh := abs_norm_sub_norm_le (WithLp.toLp 2 (a,δ)) (WithLp.toLp 2 (b,δ))
  have hn (c : ℝ) : ‖WithLp.toLp 2 (c,δ)‖ = √(c ^ 2 + δ ^ 2) := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp
  have hd : ‖WithLp.toLp 2 (a,δ) - WithLp.toLp 2 (b,δ)‖ = |a - b| := by
    rw [← WithLp.toLp_sub,WithLp.prod_norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  rwa [hn,hn,hd] at hh

/-- The classical derivative of the regularized length. -/
theorem regular_deriv {δ : ℝ} (hg : IsPositiveOn g O) (hx : x ∈ O) (hδ : 0 < δ)
    (hU : DifferentiableAt ℝ U x) :
    fderiv ℝ (regular g δ U) x = slope (g x) (covariant g U (fderiv ℝ U) x) (U x) δ := by
  have hq := (pair_hasFDeriv hg.toIsMetricOn hx hU hU 0).1
  have hp : 0 < pair (g x) (U x) (U x) + δ ^ 2 :=
    add_pos_of_nonneg_of_pos ((hg.form hx).pair_nonneg _) (by positivity)
  have h := ((hq.hasFDerivAt.add_const (δ ^ 2)).sqrt hp.ne').sub_const δ
  ext v
  change fderiv ℝ (fun y => √(pair (g y) (U y) (U y) + δ ^ 2) - δ) x v = _
  rw [h.fderiv,slope_apply,smul_apply,smul_eq_mul,pair_deriv hg hx hU]
  field_simp

theorem regular_smooth {δ : ℝ} {n : ℕ∞} (hg : IsPositiveOn g O) (hδ : 0 < δ)
    (hU : ContDiffOn ℝ n U O) : ContDiffOn ℝ n (regular g δ U) O := by
  have h : ContDiffOn ℝ n (fun y => pair (g y) (U y) (U y)) O := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    have hi : ContDiffOn ℝ n (fun y => inv (g y) i j) O :=
      (smooth_inv hg.toIsMetricOn i j).of_le (by exact_mod_cast le_top)
    exact hi.mul ((hU.clm_apply contDiffOn_const).inner ℝ (hU.clm_apply contDiffOn_const))
  exact ((h.add contDiffOn_const).sqrt fun y hy =>
    (add_pos_of_nonneg_of_pos ((hg.form hy).pair_nonneg _) (by positivity)).ne').sub
      contDiffOn_const

end Curvature.Restart.Completed
