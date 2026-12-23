import Curvature.LeafInverse.Chart

/-!
# Orthonormal frames on a leaf

For the elliptic lemmas on a leaf in Part 17. A smooth global orthonormal frame computes the
metric length of a covector as a square sum. The size of the second derivatives `d²u = (e_i e_j u)`
is the square sum of the components of the weak differentials of the functions `e_j u`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafInverse
open Green (Covector covectorLength)
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

/-- A smooth global orthonormal frame. -/
structure Frame (g : BilinearField I M) where
  e : ∀ x : M, Basis (Fin 3) ℝ (TangentSpace I x)
  ortho : ∀ x, Observer.OrthoFrame (g x).toBilinForm (e x)
  smooth : ∀ i, SmoothField I fun x => e x i

namespace Frame

variable {g : BilinearField I M} (F : Frame g)

/-- The components `e_j u` of a covector field. -/
def component (q : Covector M) (j : Fin 3) (x : M) : ℝ := q x (F.e x j)

/-- The size `(∑ |e_i e_j u|²)^(1/2)`, where `r j` is the weak differential of `e_j u`. -/
def secondSize (r : Fin 3 → Covector M) (x : M) : ℝ :=
  √(∑ i, ∑ j, F.component (r j) i x ^ 2)

omit F in
theorem length_nonneg (q : Covector M) (x : M) : 0 ≤ covectorLength g q x := Real.sqrt_nonneg _

theorem secondSize_nonneg (r : Fin 3 → Covector M) (x : M) : 0 ≤ F.secondSize r x :=
  Real.sqrt_nonneg _

variable [IsManifold I ∞ M] (hg : IsRiemannian I g)
include hg

theorem length_sq (q : Covector M) (x : M) :
    covectorLength g q x ^ 2 = ∑ i, F.component q i x ^ 2 := by
  have h := CoordinateDensity.covectorSq_frame (hg.toSmoothMetric.invertible x) (F.ortho x) (q x)
  rw [CoordinateDensity.covectorSq_real] at h
  rw [covectorLength,h,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs,sq_abs]; rfl

theorem component_le (q : Covector M) (i : Fin 3) (x : M) :
    |F.component q i x| ≤ covectorLength g q x := by
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [F.length_sq hg]
  exact Finset.single_le_sum (f := fun i => F.component q i x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem length_le (q : Covector M) (x : M) :
    covectorLength g q x ≤ ∑ i, |F.component q i x| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [F.length_sq hg]
  simp only [Fin.sum_univ_three,← sq_abs (F.component q _ x)]
  nlinarith [mul_nonneg (abs_nonneg (F.component q 0 x)) (abs_nonneg (F.component q 1 x)),
    mul_nonneg (abs_nonneg (F.component q 0 x)) (abs_nonneg (F.component q 2 x)),
    mul_nonneg (abs_nonneg (F.component q 1 x)) (abs_nonneg (F.component q 2 x))]

theorem second_length (r : Fin 3 → Covector M) (j : Fin 3) (x : M) :
    covectorLength g (r j) x ≤ F.secondSize r x := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [F.length_sq hg]
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
    (f := fun j => F.component (r j) i x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

end Frame

end Curvature.LeafInverse
