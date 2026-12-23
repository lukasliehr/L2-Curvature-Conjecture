import Curvature.LinearAlgebra.EllipticBounds
import Curvature.Restart.Completed.Covectors
import Mathlib.Analysis.Matrix.Order

/-!
# Coordinate arrays and geometric lengths

For `st:restart:completed-wave:spaces`. A covector is identified with the array of its values on
the axes, with the Euclidean square sum. For a form between `Λ⁻¹` and `Λ` each covariant index
costs `Λ^{1/2}` in either direction. The bound for vector valued covectors follows from the scalar
one since a positive semidefinite matrix is a Gram matrix.
-/

open Module Set
open scoped RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form gram)
open Sobolev (Domain axis Gradient)

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Form (Domain d)} {Λ : ℝ}

section Arrays

/-- The coordinate array of a covector. -/
def arr (U : Domain d →L[ℝ] F) : Gradient d F := WithLp.toLp 2 fun i => U (axis i)

/-- The coordinate array of a tensor of rank two. The first index is the first slot. -/
def arr₂ (A : Domain d →L[ℝ] Domain d →L[ℝ] F) : Gradient d (Gradient d F) :=
  WithLp.toLp 2 fun i => arr (A (axis i))

/-- The covector with a given array. -/
def cov : Gradient d F →L[ℝ] (Domain d →L[ℝ] F) :=
  ∑ i, ((ContinuousLinearMap.smulRightL ℝ (Domain d) F (EuclideanSpace.proj i)).comp
    (PiLp.proj 2 (fun _ : Fin d => F) i : Gradient d F →L[ℝ] F))

/-- The tensor of rank two with a given array. -/
def cov₂ : Gradient d (Gradient d F) →L[ℝ] (Domain d →L[ℝ] Domain d →L[ℝ] F) :=
  ((ContinuousLinearMap.compL ℝ (Domain d) (Gradient d F) (Domain d →L[ℝ] F)) cov).comp cov

theorem cov_apply (a : Gradient d F) (v : Domain d) : cov a v = ∑ i, v i • a i := by
  simp only [cov,sum_apply]
  rfl

theorem cov_axis (a : Gradient d F) (i : Fin d) : cov a (axis i) = a i := by
  rw [cov_apply,Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ hj
    simp [axis,hj]
  · simp

theorem cov₂_apply (a : Gradient d (Gradient d F)) (v : Domain d) : cov₂ a v = cov (cov a v) := rfl

theorem cov₂_axis (a : Gradient d (Gradient d F)) (i : Fin d) : cov₂ a (axis i) = cov (a i) := by
  rw [cov₂_apply,cov_axis]

theorem arr_cov (a : Gradient d F) : arr (cov a) = a := by
  ext i
  exact cov_axis a i

theorem arr₂_cov (a : Gradient d (Gradient d F)) : arr₂ (cov₂ a) = a := by
  refine PiLp.ext fun i => ?_
  change arr (cov₂ a (axis i)) = a i
  rw [cov₂_axis,arr_cov]

theorem cov_arr (U : Domain d →L[ℝ] F) : cov (arr U) = U := by
  ext v
  rw [cov_apply,apply_eq_sum U]
  rfl

theorem cov₂_arr (A : Domain d →L[ℝ] Domain d →L[ℝ] F) : cov₂ (arr₂ A) = A := by
  ext v : 1
  rw [cov₂_apply,apply_eq_sum A v,cov_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (v i • ·) (cov_arr _)

/-- Covectors and arrays are the same space. -/
def arrE (d : ℕ) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    (Domain d →L[ℝ] F) ≃L[ℝ] Gradient d F :=
  .equivOfInverse
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ F (axis i))) cov cov_arr arr_cov

/-- Tensors of rank two and arrays are the same space. -/
def arrE₂ (d : ℕ) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    (Domain d →L[ℝ] Domain d →L[ℝ] F) ≃L[ℝ] Gradient d (Gradient d F) :=
  .equivOfInverse ((arrE d (Gradient d F)).toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ (Domain d) (Domain d →L[ℝ] F) (Gradient d F)
      (arrE d F).toContinuousLinearMap)) cov₂ cov₂_arr arr₂_cov

theorem arrE_apply (U : Domain d →L[ℝ] F) : arrE d F U = arr U := rfl

theorem arrE₂_apply (A : Domain d →L[ℝ] Domain d →L[ℝ] F) : arrE₂ d F A = arr₂ A := rfl

theorem arr_add (U W : Domain d →L[ℝ] F) : arr (U + W) = arr U + arr W := rfl

theorem arr₂_add (A C : Domain d →L[ℝ] Domain d →L[ℝ] F) : arr₂ (A + C) = arr₂ A + arr₂ C := rfl

theorem arr₂_sub (A C : Domain d →L[ℝ] Domain d →L[ℝ] F) : arr₂ (A - C) = arr₂ A - arr₂ C := rfl

theorem arr₂_neg (A : Domain d →L[ℝ] Domain d →L[ℝ] F) : arr₂ (-A) = -arr₂ A := rfl

theorem norm_arr_sq (U : Domain d →L[ℝ] F) : ‖arr U‖ ^ 2 = ∑ i, ‖U (axis i)‖ ^ 2 :=
  Sobolev.gradient_norm_sq _

theorem norm_arr₂_sq (A : Domain d →L[ℝ] Domain d →L[ℝ] F) :
    ‖arr₂ A‖ ^ 2 = ∑ i, ∑ j, ‖A (axis i) (axis j)‖ ^ 2 := by
  rw [Sobolev.gradient_norm_sq]
  exact Finset.sum_congr rfl fun i _ => norm_arr_sq _

/-- The Cauchy-Schwarz inequality for the value of a covector. -/
theorem apply_le_arr (U : Domain d →L[ℝ] F) (v : Domain d) : ‖U v‖ ≤ ‖arr U‖ * ‖v‖ := by
  rw [apply_eq_sum U v]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul,mul_comm ‖v _‖]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  rw [← norm_arr_sq,Real.sqrt_sq (norm_nonneg _),← EuclideanSpace.norm_eq]

theorem norm_le_arr (U : Domain d →L[ℝ] F) : ‖U‖ ≤ ‖arr U‖ :=
  U.opNorm_le_bound (norm_nonneg _) (apply_le_arr U)

theorem norm_le_arr₂ (A : Domain d →L[ℝ] Domain d →L[ℝ] F) : ‖A‖ ≤ ‖arr₂ A‖ :=
  A.opNorm_le_bound (norm_nonneg _) fun v => (norm_le_arr (A v)).trans
    (apply_le_arr ((arrE d F).toContinuousLinearMap.comp A) v)

/-- For a real covector the array has the operator norm. -/
theorem norm_arr_real (U : Domain d →L[ℝ] ℝ) : ‖arr U‖ = ‖U‖ := by
  refine le_antisymm ?_ (norm_le_arr U)
  have h : ‖arr U‖ ^ 2 ≤ ‖U‖ * ‖arr U‖ := by
    have he : U (arr U) = ‖arr U‖ ^ 2 := by
      rw [apply_eq_sum U,norm_arr_sq]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Real.norm_eq_abs,sq_abs,sq]
        rfl
    rw [← he]
    exact (le_abs_self _).trans (U.le_opNorm _)
  rcases (norm_nonneg (arr U)).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [sq] at h) h₀

end Arrays

/-- A positive semidefinite real matrix acts on arrays in an inner product space. -/
theorem psd_inner {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (W : n → F) : 0 ≤ ∑ i, ∑ j, M i j * ⟪W i,W j⟫ := by
  obtain ⟨N,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have h : ∑ i, ∑ j, (star N * N) i j * ⟪W i,W j⟫ = ∑ k, ‖∑ i, N k i • W i‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,real_inner_smul_left,
      real_inner_smul_right,Matrix.mul_apply,Finset.sum_mul,Matrix.star_apply,star_trivial]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm,Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [h]
  positivity

/-- A symmetric form between `Λ⁻¹` and `Λ` times the Euclidean form. -/
structure Elliptic (B : Form (Domain d)) (Λ : ℝ) : Prop where
  symm : ∀ u v, B u v = B v u
  one_le : 1 ≤ Λ
  lower : ∀ v, Λ⁻¹ * ‖v‖ ^ 2 ≤ B v v
  upper : ∀ v, B v v ≤ Λ * ‖v‖ ^ 2

namespace Elliptic

variable (h : Elliptic B Λ)
include h

theorem pos : 0 < Λ := zero_lt_one.trans_le h.one_le

theorem positive : Positive B where
  symm := h.symm
  pos v hv := lt_of_lt_of_le (mul_pos (inv_pos.mpr h.pos) (by positivity)) (h.lower v)

theorem norm_sq_le (v : Domain d) : ‖v‖ ^ 2 ≤ Λ * B v v := by
  have := mul_le_mul_of_nonneg_left (h.lower v) h.pos.le
  rwa [mul_inv_cancel_left₀ h.pos.ne'] at this

/-- The form controls a vector by its lowered covector. -/
theorem norm_le_lower (v : Domain d) : ‖v‖ ≤ Λ * ‖B v‖ := by
  rcases (norm_nonneg v).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact mul_nonneg h.pos.le (norm_nonneg _)
  refine le_of_mul_le_mul_right ?_ h₀
  calc ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := (sq _).symm
    _ ≤ Λ * B v v := h.norm_sq_le v
    _ ≤ Λ * (‖B v‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((B v).le_opNorm v)) h.pos.le
    _ = Λ * ‖B v‖ * ‖v‖ := (mul_assoc _ _ _).symm

/-- The two bounds for a real covector. -/
theorem scalar_bounds (U : Domain d →L[ℝ] ℝ) :
    ‖U‖ ^ 2 ≤ Λ * pair B U U ∧ pair B U U ≤ Λ * ‖U‖ ^ 2 := by
  obtain ⟨b,hb⟩ := h.positive.exists_frame
  have hb' (a c : Fin d) : B (b a) (b c) = if a = c then 1 else 0 := hb a c
  let v := ∑ a, U (b a) • b a
  have hq : pair B U U = ∑ a, U (b a) ^ 2 := by
    rw [pair_frame hb]
    exact Finset.sum_congr rfl fun a _ => by rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hv (w : Domain d) : B v w = U w := by
    conv_rhs => rw [← b.sum_repr w]
    conv_lhs => rw [← b.sum_repr w]
    simp only [v,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hb',mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hU : U v = pair B U U := by
    rw [hq]
    simp only [v,map_sum,map_smul,smul_eq_mul,sq]
  have hB : B v v = pair B U U := (hv v).trans hU
  have hp : 0 ≤ pair B U U := h.positive.pair_nonneg U
  have hn := h.norm_sq_le v
  rw [hB] at hn
  constructor
  · have hs : ‖U‖ ≤ √(Λ * pair B U U) := by
      refine U.opNorm_le_bound (Real.sqrt_nonneg _) fun w => ?_
      have hc := abs_real_inner_le_norm (values b (B v)) (values b (B w))
      have he : ∑ a, B v (b a) * B w (b a) = B v w := by
        conv_rhs => rw [← b.sum_repr w]
        simp only [map_sum,map_smul,smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm]
        congr 1
        conv_lhs => rw [← b.sum_repr w]
        simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hb',mul_ite,mul_one,mul_zero,
          Finset.sum_ite_eq',Finset.mem_univ,if_true]
      have hl (u : Domain d) : ‖values b (B u)‖ ^ 2 = B u u := by
        rw [← real_inner_self_eq_norm_sq,← pair_values hb,pair_frame hb]
        conv_rhs => rw [← b.sum_repr u]
        simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hr : B u (b a) = b.repr u a := by
          conv_lhs => rw [← b.sum_repr u]
          simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hb',mul_ite,mul_one,mul_zero,
            Finset.sum_ite_eq',Finset.mem_univ,if_true]
        have hs : ∑ c, b.repr u c * B (b c) (b a) = b.repr u a := by
          simp only [hb',mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        rw [hr,hs]
        rfl
      have hi : ⟪values b (B v),values b (B w)⟫ = U w := by
        rw [← pair_values hb,pair_frame hb,← hv w,← he]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hi] at hc
      refine hc.trans ?_
      rw [← Real.sqrt_sq (norm_nonneg (values b (B v))),
        ← Real.sqrt_sq (norm_nonneg (values b (B w))),hl,hl,hB,← Real.sqrt_mul hp]
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (mul_nonneg h.pos.le hp),mul_comm Λ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.upper w) hp
    calc ‖U‖ ^ 2 ≤ √(Λ * pair B U U) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
      _ = _ := Real.sq_sqrt (mul_nonneg h.pos.le hp)
  · rcases hp.eq_or_lt with h₀ | h₀
    · rw [← h₀]
      exact mul_nonneg h.pos.le (sq_nonneg _)
    refine le_of_mul_le_mul_right ?_ h₀
    calc pair B U U * pair B U U = U v ^ 2 := by rw [hU,sq]
      _ ≤ (‖U‖ * ‖v‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (U.le_opNorm v) 2
      _ = ‖U‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖U‖ ^ 2 * (Λ * pair B U U) := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
      _ = Λ * ‖U‖ ^ 2 * pair B U U := by ring

end Elliptic

end Curvature.Restart.Completed
