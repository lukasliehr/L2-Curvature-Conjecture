import Curvature.Angular.Mixed.Toolkit
import Curvature.Angular.Comparison.RealForm

/-!
# Positivity of the polynomial part of the mixed form

Lemma 80.64 (`st:p1-sphere:positive`). The induction hypothesis covers
all real scalar fields simultaneously. Thus it can be applied both to a
given field and to its products with the three coordinate functions.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

variable {u : Sphere → ℝ} {X : Sphere → Space}

private def coordMul (j : Fin 3) (u : Sphere → ℝ) (z : Sphere) : ℝ :=
  u z * (z : Space) j

private theorem coordMul_memLp (hu : MemLp u 2 σ) (j : Fin 3) :
    MemLp (coordMul j u) 2 σ := by
  have hc : Continuous (fun z : Sphere => (z : Space) j) :=
    (IsPoly.coord j).continuous.comp continuous_subtype_val
  exact (hc.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) σ).mul' hu

/-- Scalar form with kernel the `k`-th power of `x`. -/
def powerForm (k : ℕ) (u : Sphere → ℝ) : ℝ :=
  ∫ p : Sphere × Sphere, u p.1 * u p.2 * x p.1 p.2 ^ k ∂pairMeasure

theorem powerForm_integrable (k : ℕ) (hu : MemLp u 2 σ) :
    Integrable (fun p : Sphere × Sphere => u p.1 * u p.2 * x p.1 p.2 ^ k) pairMeasure :=
  integrable_mul_kernel hu hu (continuous_x.pow k)

theorem powerForm_zero (u : Sphere → ℝ) : powerForm 0 u = (∫ z, u z ∂σ) ^ 2 := by
  simp only [powerForm, pow_zero, mul_one, pairMeasure, integral_prod_mul, sq]

private theorem powerForm_succ (k : ℕ) (hu : MemLp u 2 σ) :
    2 * powerForm (k + 1) u = powerForm k u + ∑ j, powerForm k (coordMul j u) := by
  let f (j : Fin 3) (p : Sphere × Sphere) :=
    coordMul j u p.1 * coordMul j u p.2 * x p.1 p.2 ^ k
  have hi (j : Fin 3) (_ : j ∈ Finset.univ) : Integrable (f j) pairMeasure :=
    powerForm_integrable k (coordMul_memLp hu j)
  unfold powerForm
  rw [← integral_const_mul, ← integral_finsetSum _ hi,
    ← integral_add (powerForm_integrable k hu) (integrable_finsetSum _ hi)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have he : 2 * x p.1 p.2 = 1 + ∑ j, (p.1 : Space) j * (p.2 : Space) j := by
    simp only [x, xSpace, PiLp.inner_apply, Real.inner_apply]
    ring
  calc
    _ = u p.1 * u p.2 * x p.1 p.2 ^ k * (2 * x p.1 p.2) := by ring
    _ = _ := by
      rw [he, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold f coordMul
      ring

theorem powerForm_nonneg (k : ℕ) (hu : MemLp u 2 σ) : 0 ≤ powerForm k u := by
  induction k generalizing u with
  | zero => rw [powerForm_zero]; exact sq_nonneg _
  | succ k ih =>
    have h := add_nonneg (ih hu) (Finset.sum_nonneg
      (s := Finset.univ) fun j _ => ih (coordMul_memLp hu j))
    rw [← powerForm_succ k hu] at h
    linarith

theorem integral_P_nonneg (N : ℕ) (hu : MemLp u 2 σ) :
    0 ≤ ∫ p : Sphere × Sphere, u p.1 * u p.2 * P N (x p.1 p.2) ∂pairMeasure := by
  simp only [P, Finset.mul_sum, integral_finsetSum _ fun k _ => powerForm_integrable k hu]
  exact Finset.sum_nonneg fun k _ => powerForm_nonneg k hu

private theorem field_coord_memLp (hX : MemLp X 2 σ) (j : Fin 3) :
    MemLp (fun z => X z j) 2 σ :=
  hX.mono ((IsPoly.coord j).continuous.comp_aestronglyMeasurable hX.1)
    (.of_forall fun z => PiLp.norm_apply_le (X z) j)

private theorem field_coord_integrable (N : ℕ) (hX : MemLp X 2 σ) (j : Fin 3) :
    Integrable (fun p : Sphere × Sphere => X p.1 j * X p.2 j * P N (x p.1 p.2)) pairMeasure := by
  refine integrable_mul_kernel (field_coord_memLp hX j) (field_coord_memLp hX j) ?_
  unfold P
  exact continuous_finsetSum _ fun i _ => continuous_x.pow i

theorem integral_P_inner_integrable (N : ℕ) (hX : MemLp X 2 σ) :
    Integrable (fun p : Sphere × Sphere => ⟪X p.1, X p.2⟫ * P N (x p.1 p.2)) pairMeasure := by
  simp only [PiLp.inner_apply, Real.inner_apply, Finset.sum_mul]
  exact integrable_finsetSum _ fun j _ => field_coord_integrable N hX j

/-- The nonnegative term may be discarded in an upper estimate. -/
theorem integral_P_inner_nonneg (N : ℕ) (hX : MemLp X 2 σ) :
    0 ≤ ∫ p : Sphere × Sphere, ⟪X p.1, X p.2⟫ * P N (x p.1 p.2) ∂pairMeasure := by
  simp only [PiLp.inner_apply, Real.inner_apply, Finset.sum_mul,
    integral_finsetSum _ fun j _ => field_coord_integrable N hX j]
  exact Finset.sum_nonneg fun j _ => integral_P_nonneg N (field_coord_memLp hX j)

end Curvature.Angular
