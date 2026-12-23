import Curvature.Restart.Completed.Compatibility
import Curvature.Restart.Completed.Spaces.Arrays
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Holder

/-!
# Comparison of geometric and coordinate norms

First step of `st:restart:completed-wave:spaces`. A covariant tensor of rank `k` satisfies the
pointwise comparison with factor `Λ^{k/2}`, the volume density lies between `Λ^{-3/2}` and
`Λ^{3/2}`, so the factor in `Lᵖ` is `Λ^{k/2+3/(2p)}`. The Christoffel array costs `3Λ/2` times
the array of first derivatives of the metric.
-/

open MeasureTheory Module Set
open scoped ENNReal RealInnerProductSpace Matrix
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form gram christoffel IsMetricOn)
open Sobolev (Domain axis Gradient)

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Form (Domain d)} {Λ : ℝ}

namespace Elliptic

variable (h : Elliptic B Λ)
include h

theorem inv_sum (y : Fin d → ℝ) :
    ∑ i, y i ^ 2 ≤ Λ * ∑ i, ∑ j, inv B i j * (y i * y j) ∧
      ∑ i, ∑ j, inv B i j * (y i * y j) ≤ Λ * ∑ i, y i ^ 2 := by
  let U : Domain d →L[ℝ] ℝ := cov (WithLp.toLp 2 y)
  have hU (i : Fin d) : U (axis i) = y i := cov_axis _ i
  have hs := h.scalar_bounds U
  have hp : pair B U U = ∑ i, ∑ j, inv B i j * (y i * y j) := by
    simp only [pair,hU]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.inner_apply,conj_trivial,mul_comm (y j)]
  have hn : ‖U‖ ^ 2 = ∑ i, y i ^ 2 := by
    rw [← norm_arr_real,norm_arr_sq]
    exact Finset.sum_congr rfl fun i _ => by rw [hU,Real.norm_eq_abs,sq_abs]
  rwa [hp,hn] at hs

/-- The bounds for a covector with values in an inner product space. -/
theorem pair_bounds (U : Domain d →L[ℝ] F) :
    ‖arr U‖ ^ 2 ≤ Λ * pair B U U ∧ pair B U U ≤ Λ * ‖arr U‖ ^ 2 := by
  have hsymm := h.positive.inv_symm
  have hdiag (W : Fin d → F) : ∑ i, ∑ j, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ⟪W i,W j⟫ =
      ∑ i, ‖W i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      real_inner_self_eq_norm_sq]
  have hq (M : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) :
      star y ⬝ᵥ M *ᵥ y = ∑ i, ∑ j, M i j * (y i * y j) := by
    simp only [star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hy (y : Fin d → ℝ) : ∑ i, ∑ j, (1 : Matrix (Fin d) (Fin d) ℝ) i j * (y i * y j) =
      ∑ i, y i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      sq]
  have h₁ : (Λ • Matrix.of (inv B) - 1).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_)
      fun y => ?_
    · simp only [star_trivial,Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,Matrix.one_apply,
        hsymm j i,eq_comm]
    · have := (h.inv_sum y).1
      rw [hq]
      simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,hy,Matrix.smul_apply,smul_eq_mul,
        Matrix.of_apply,mul_assoc,← Finset.mul_sum]
      linarith
  have h₂ : (Λ • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.of (inv B)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_)
      fun y => ?_
    · simp only [star_trivial,Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,Matrix.one_apply,
        hsymm j i,eq_comm]
    · have := (h.inv_sum y).2
      rw [hq]
      simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,Matrix.smul_apply,smul_eq_mul,
        Matrix.of_apply,mul_assoc,← Finset.mul_sum,hy]
      linarith
  have e₁ := psd_inner h₁ fun i => U (axis i)
  have e₂ := psd_inner h₂ fun i => U (axis i)
  simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,Matrix.smul_apply,smul_eq_mul,
    Matrix.of_apply,mul_assoc,← Finset.mul_sum,hdiag] at e₁ e₂
  rw [norm_arr_sq,pair]
  exact ⟨by linarith,by linarith⟩

theorem length_bounds (U : Domain d →L[ℝ] F) :
    ‖arr U‖ ≤ √Λ * length B U ∧ length B U ≤ √Λ * ‖arr U‖ := by
  obtain ⟨h₁,h₂⟩ := h.pair_bounds U
  have hn := norm_nonneg (arr U)
  rw [length,← Real.sqrt_mul h.pos.le]
  refine ⟨Real.le_sqrt_of_sq_le h₁,?_⟩
  rw [← Real.sqrt_sq hn,← Real.sqrt_mul h.pos.le]
  exact Real.sqrt_le_sqrt h₂

/-- Two covariant indices cost one factor `Λ`. -/
theorem length₂_bounds (A : Domain d →L[ℝ] Domain d →L[ℝ] F) :
    ‖arr₂ A‖ ≤ Λ * length₂ B A ∧ length₂ B A ≤ Λ * ‖arr₂ A‖ := by
  obtain ⟨b,hb⟩ := h.positive.exists_frame
  have hs : ∑ a, ‖arr (A (b a))‖ ^ 2 = ∑ j, pair B (A.flip (axis j)) (A.flip (axis j)) := by
    simp_rw [norm_arr_sq,pair_frame hb,real_inner_self_eq_norm_sq,ContinuousLinearMap.flip_apply]
    exact Finset.sum_comm
  have hf : ∑ j, ‖arr (A.flip (axis j))‖ ^ 2 = ‖arr₂ A‖ ^ 2 := by
    simp_rw [norm_arr_sq,norm_arr₂_sq,ContinuousLinearMap.flip_apply]
    exact Finset.sum_comm
  have hp : pair₂ B A A = ∑ a, pair B (A (b a)) (A (b a)) := pair₂_frame hb A A
  have h₁ : ‖arr₂ A‖ ^ 2 ≤ Λ ^ 2 * pair₂ B A A := by
    rw [← hf,hp,sq,mul_assoc]
    calc ∑ j, ‖arr (A.flip (axis j))‖ ^ 2
        ≤ ∑ j, Λ * pair B (A.flip (axis j)) (A.flip (axis j)) :=
          Finset.sum_le_sum fun j _ => (h.pair_bounds (A.flip (axis j))).1
      _ = Λ * ∑ a, ‖arr (A (b a))‖ ^ 2 := by rw [hs,Finset.mul_sum]
      _ ≤ Λ * ∑ a, Λ * pair B (A (b a)) (A (b a)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (h.pair_bounds (A (b a))).1)
            h.pos.le
      _ = _ := by rw [← Finset.mul_sum]
  have h₂ : pair₂ B A A ≤ Λ ^ 2 * ‖arr₂ A‖ ^ 2 := by
    rw [← hf,hp,sq,mul_assoc]
    calc ∑ a, pair B (A (b a)) (A (b a)) ≤ ∑ a, Λ * ‖arr (A (b a))‖ ^ 2 :=
          Finset.sum_le_sum fun a _ => (h.pair_bounds (A (b a))).2
      _ = Λ * ∑ j, pair B (A.flip (axis j)) (A.flip (axis j)) := by rw [← hs,Finset.mul_sum]
      _ ≤ Λ * ∑ j, Λ * ‖arr (A.flip (axis j))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => (h.pair_bounds (A.flip (axis j))).2) h.pos.le
      _ = _ := by rw [← Finset.mul_sum]
  have hq : √(Λ ^ 2) = Λ := Real.sqrt_sq h.pos.le
  constructor
  · calc ‖arr₂ A‖ ≤ √(Λ ^ 2 * pair₂ B A A) := Real.le_sqrt_of_sq_le h₁
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),hq,length₂]
  · calc length₂ B A ≤ √(Λ ^ 2 * ‖arr₂ A‖ ^ 2) := Real.sqrt_le_sqrt h₂
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),hq,Real.sqrt_sq (norm_nonneg _)]

end Elliptic

section Connection

/-- The array of first derivatives of a metric, with the derivative index first. -/
def arr₃ (A : Domain d →L[ℝ] Form (Domain d)) : Gradient d (Gradient d (Gradient d ℝ)) :=
  WithLp.toLp 2 fun k => arr₂ (A (axis k))

theorem norm_arr₃_sq (A : Domain d →L[ℝ] Form (Domain d)) :
    ‖arr₃ A‖ ^ 2 = ∑ k, ∑ i, ∑ j, A (axis k) (axis i) (axis j) ^ 2 := by
  rw [Sobolev.gradient_norm_sq]
  refine Finset.sum_congr rfl fun k _ => (norm_arr₂_sq _).trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [Real.norm_eq_abs,sq_abs]

variable {G : Domain d → Form (Domain d)} {O : Set (Domain d)} {x : Domain d}

/-- The pointwise bound of the Christoffel array. -/
theorem christoffel_array (hG : IsMetricOn G O) (hx : x ∈ O) (h : Elliptic (G x) Λ) :
    ‖arr₂ (christoffel G x)‖ ≤ 3 * Λ / 2 * ‖arr₃ (fderiv ℝ G x)‖ := by
  set A := fderiv ℝ G x
  have hΛ := h.pos
  have hl (i j l : Fin d) : G x (christoffel G x (axis i) (axis j)) (axis l) =
      1/2 * (A (axis i) (axis j) (axis l) + A (axis j) (axis i) (axis l) -
        A (axis l) (axis i) (axis j)) := by
    rw [Chart.christoffel_apply,(hG.invertible x hx).self_apply_inverse]
    rfl
  have he (i j : Fin d) : ‖christoffel G x (axis i) (axis j)‖ ^ 2 ≤ Λ ^ 2 * ∑ l, (3/4) *
      (A (axis i) (axis j) (axis l) ^ 2 + A (axis j) (axis i) (axis l) ^ 2 +
        A (axis l) (axis i) (axis j) ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h.norm_le_lower _) 2).trans ?_
    rw [mul_pow,← norm_arr_real,norm_arr_sq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (sq_nonneg _)
    rw [hl,Real.norm_eq_abs,sq_abs]
    set a := A (axis i) (axis j) (axis l)
    set b := A (axis j) (axis i) (axis l)
    set c := A (axis l) (axis i) (axis j)
    nlinarith [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (b+c)]
  have hs : ‖arr₂ (christoffel G x)‖ ^ 2 ≤ (3 * Λ / 2 * ‖arr₃ A‖) ^ 2 := by
    rw [norm_arr₂_sq,mul_pow,norm_arr₃_sq]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j).trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum,Finset.sum_add_distrib]
    have e₁ : ∑ i, ∑ j, ∑ l, A (axis j) (axis i) (axis l) ^ 2 =
        ∑ k, ∑ i, ∑ j, A (axis k) (axis i) (axis j) ^ 2 := Finset.sum_comm
    have e₂ : ∑ i, ∑ j, ∑ l, A (axis l) (axis i) (axis j) ^ 2 =
        ∑ k, ∑ i, ∑ j, A (axis k) (axis i) (axis j) ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
      exact Finset.sum_comm
    rw [e₁,e₂]
    ring
  exact le_of_sq_le_sq hs (by positivity)

/-- The connection term of a covector. -/
theorem connection_array (U : Domain d →L[ℝ] F) (Γ : Domain d →L[ℝ] Domain d →L[ℝ] Domain d) :
    ‖arr₂ ((ContinuousLinearMap.compL ℝ (Domain d) (Domain d) F U).comp Γ)‖ ≤
      ‖arr₂ Γ‖ * ‖arr U‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,norm_arr₂_sq,norm_arr₂_sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow,mul_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) (apply_le_arr U _) 2

end Connection

end Curvature.Restart.Completed
