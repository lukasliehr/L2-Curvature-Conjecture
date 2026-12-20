import Curvature.Angular.Mixed.Defs
import Curvature.Angular.Mixed.Integration

/-!
# Energy representation of the mixed form

Construct the polynomial potential from the second-slot rotations of `F`.
The moment identity holds on the sphere, so the subsequent rotation in
the second variable uses `R_congr` on restrictions.
-/

open MeasureTheory

noncomputable section

namespace Curvature.Angular

def mixedPart (N : ℕ) (X : Sphere → Space) (j : Fin 3) : Space → ℝ :=
  polyAction (rotW j (FSpace N)) (angularCoeff X j)

def mixedPotential (N : ℕ) (X : Sphere → Space) (z : Space) : ℝ :=
  ∑ j, mixedPart N X j z

variable {X : Sphere → Space}

theorem mixedPart_poly (N : ℕ) (hX : MemLp X 2 σ) (j : Fin 3) :
    IsPoly (mixedPart N X j) :=
  ((isPairPoly_FSpace N).rot₂ j).action (angularCoeff_memLp hX j)

theorem mixedPotential_poly (N : ℕ) (hX : MemLp X 2 σ) :
    IsPoly (mixedPotential N X) :=
  IsPoly.sum _ (f := mixedPart N X) fun j _ => mixedPart_poly N hX j

theorem R_mixedPotential (N : ℕ) (hX : MemLp X 2 σ) (i : Fin 3) (z : Space) :
    R i (mixedPotential N X) z =
      ∑ j, polyAction (rotZ i (rotW j (FSpace N))) (angularCoeff X j) z := by
  unfold mixedPotential
  rw [R_sum _ (f := mixedPart N X) (fun j _ => mixedPart_poly N hX j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mixedPart, ((isPairPoly_FSpace N).rot₂ j).R_action (angularCoeff_memLp hX j)]

/-- The first pairing in the mixed-form argument. -/
theorem mixedForm_pairing (N : ℕ) (hX : MemLp X 2 σ) :
    mixedForm N X = ∑ i, ∫ z : Sphere, angularCoeff X i z * R i (mixedPotential N X) z ∂σ := by
  unfold mixedForm
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi (j : Fin 3) := ((isPairPoly_FSpace N).rot₂ j).rot₁ i
  have ha := angularCoeff_memLp hX
  have hj (j : Fin 3) : Integrable (fun z : Sphere =>
      angularCoeff X i z * polyAction (rotZ i (rotW j (FSpace N))) (angularCoeff X j) z) σ :=
    (ha i).integrable_mul ((hi j).action (ha j)).memLp
  simp_rw [R_mixedPotential N hX i, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hj j)]
  exact Finset.sum_congr rfl fun j _ => ((hi j).pairing (ha i) (ha j)).symm

/-- Differentiate the moment identity only along the sphere in the other variable. -/
theorem lapZ_FSpace_rotW (N : ℕ) (j : Fin 3) (z w : Sphere) :
    lapZ (rotW j (FSpace N)) z w = -rotZ j (JSpace N) z w := by
  rw [(isPairPoly_FSpace N).lapZ_rotW, rotW, rotZ, R_JSpace, neg_neg]
  have h := R_congr ((isPairPoly_FSpace N).laplacian.second z)
    ((isPoly_JSpace_right N z).sub (.const 1)) (A_F N z) j w
  simpa only [R_sub (isPoly_JSpace_right N z) (.const 1), R_const, sub_zero] using h

theorem A_mixedPotential (N : ℕ) (hX : MemLp X 2 σ) (z : Sphere) :
    A (mixedPotential N X) z =
      ∑ j, -R j (polyAction (JSpace N) (angularCoeff X j)) z := by
  unfold mixedPotential
  rw [A_sum _ (p := mixedPart N X) (fun j _ => mixedPart_poly N hX j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ha := angularCoeff_memLp hX j
  rw [mixedPart, ((isPairPoly_FSpace N).rot₂ j).A_action ha, (isPairPoly_JSpace N).R_action ha]
  simp only [polyAction, lapZ_FSpace_rotW, mul_neg, integral_neg]

/-- Energy as a sum of bilinear forms with the nonnegative kernel `J`.
Skew-adjointness moves the rotation to the polynomial potential. -/
theorem mixed_energy (N : ℕ) (hX : MemLp X 2 σ) :
    ∑ i, lpNorm (fun z : Sphere => R i (mixedPotential N X) z) 2 σ ^ 2 =
      ∑ i, ∫ p : Sphere × Sphere, R i (mixedPotential N X) p.1 *
        angularCoeff X i p.2 * J N p.1 p.2 ∂pairMeasure := by
  have hh := mixedPotential_poly N hX
  have ha := angularCoeff_memLp hX
  have hg (i : Fin 3) := (isPairPoly_JSpace N).action (ha i)
  have hi (i : Fin 3) : Integrable (fun z : Sphere =>
      -R i (polyAction (JSpace N) (angularCoeff X i)) z * mixedPotential N X z) σ :=
    (((hg i).rot i).neg.mul hh).integrable
  simp_rw [sphere_real_lpNorm_sq (hh.rot _).memLp]
  rw [← energy hh]
  simp_rw [A_mixedPotential N hX, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ∫ p : Sphere × Sphere, R i (mixedPotential N X) p.1 *
    angularCoeff X i p.2 * JSpace N p.1 p.2 ∂pairMeasure
  rw [← (isPairPoly_JSpace N).pairing (hh.rot i).memLp (ha i)]
  simp only [neg_mul, integral_neg, integral_R_mul (hg i) hh, neg_neg]
  exact integral_congr_ae (.of_forall fun z => mul_comm _ _)

end Curvature.Angular
