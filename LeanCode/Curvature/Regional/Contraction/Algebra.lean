import Curvature.ScalarRegion.Setting.Projection
import Curvature.Regional.Background

/-!
# The spatial curl column on a projected gradient

Lemma `st:scalar-region:contraction`. All component sums use the
same real spatial vector. A single Cauchy–Schwarz estimate followed
by summation over the output index therefore costs no dimension
factor, even for the empty array.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Regional.Contraction

open WeylArray (epsilon)
open ScalarRegion (projection)

def rotate (k : Spatial) (n : Spatial → ℝ) (i : Spatial) :=
  ∑ j, epsilon i j k * n j

theorem rotate_geometry (k : Spatial) (n : Spatial → ℝ) :
    (∑ i, rotate k n i * n i) = 0 ∧
    (∑ i, rotate k n i ^ 2) = (∑ i, n i ^ 2) - n k ^ 2 := by
  fin_cases k <;> simp +decide [rotate,Fin.sum_univ_three,epsilon,barL,barR] <;> constructor <;> ring

variable {K : Type*} [Fintype K]

def size (D : K → Spatial → ℝ) : ℝ := √(∑ k, ∑ i, D k i ^ 2)

def pair (x : Spatial → ℝ) (D : K → Spatial → ℝ) : EuclideanSpace ℝ K :=
  WithLp.toLp 2 fun k => ∑ i, x i * D k i

omit [Fintype K] in
theorem pair_apply (x : Spatial → ℝ) (D : K → Spatial → ℝ) (k : K) :
    pair x D k = ∑ i, x i * D k i := rfl

theorem pair_bound (x : Spatial → ℝ) (D : K → Spatial → ℝ) :
    ‖pair x D‖ ≤ √(∑ i, x i ^ 2) * size D := by
  unfold size
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => Background.cauchy Finset.univ x (D k)

def weights (k : Spatial) (D : K → Spatial → ℝ) (i : Fin 4) : EuclideanSpace ℝ K :=
  Fin.cases 0 (fun j => pair (fun a => epsilon a j k) D) i

omit [Fintype K] in
theorem sum_apply {ι : Type*} [Fintype ι] (F : ι → EuclideanSpace ℝ K) (l : K) :
    (∑ i, F i) l = ∑ i, F i l :=
  map_sum (EuclideanSpace.proj l : EuclideanSpace ℝ K →L[ℝ] ℝ) F _

omit [Fintype K] in
theorem combine (k : Spatial) (D : K → Spatial → ℝ) (x : Fin 4 → ℝ) :
    (∑ i, x i • weights k D i) = pair (rotate k (fun j => x j.succ)) D := by
  ext l
  rw [Fin.sum_univ_succ]
  simp only [weights,Fin.cases_zero,Fin.cases_succ,smul_zero,zero_add,
    sum_apply,PiLp.smul_apply,smul_eq_mul,pair_apply,rotate,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem project_bound (k : Spatial) (D : K → Spatial → ℝ)
    (n : Spatial → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    ‖pair (rotate k n) D‖ ≤ size (fun a => projection n (D a)) := by
  obtain ⟨ho,he⟩ := rotate_geometry k n
  have hh : √(∑ i, rotate k n i ^ 2) ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
    rw [he,hn,one_pow]
    exact sub_le_self _ (sq_nonneg _)
  have hp : pair (rotate k n) D = pair (rotate k n) (fun a => projection n (D a)) := by
    ext a
    simp only [pair_apply,projection,mul_sub,← mul_assoc,Finset.sum_sub_distrib,
      ← Finset.sum_mul,ho,zero_mul,sub_zero]
  rw [hp]
  exact (pair_bound _ _).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hh)

end Curvature.Regional.Contraction
