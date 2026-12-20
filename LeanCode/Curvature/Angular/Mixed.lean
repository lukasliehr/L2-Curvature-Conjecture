import Curvature.Angular.Mixed.Energy

/-!
# The mixed form without derivatives of the data

Lemma 80.63 (`st:p1-sphere:density`). The energy involves rotations of the
polynomial potential only. The Schur inequality bounds it using the exact
row and column masses of `J`, including the case of zero energy.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Curvature.Angular

/-- Schur's estimate for the actual scalar pairing, using both marginals of `J`. -/
theorem J_schur (N : ℕ) {a b : Sphere → ℝ} (ha : MemLp a 2 σ) (hb : MemLp b 2 σ) :
    |∫ p : Sphere × Sphere, a p.1 * b p.2 * J N p.1 p.2 ∂pairMeasure| ≤
      4 * Real.pi * lpNorm a 2 σ * lpNorm b 2 σ := by
  have row (z : Sphere) :
      ∫⁻ w, ENNReal.ofReal (J N z w) ∂σ ≤ ENNReal.ofReal (4 * Real.pi) := by
    have hi : Integrable (J N z) σ := (isPoly_JSpace_right N z).integrable
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (J_nonneg N z)), integral_J_right]
  have col (w : Sphere) :
      ∫⁻ z, ENNReal.ofReal (J N z w) ∂σ ≤ ENNReal.ofReal (4 * Real.pi) := by
    have hi : Integrable (fun z => J N z w) σ := (isPoly_JSpace N w).integrable
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z => J_nonneg N z w), integral_J]
  have hs := (integral_schur (J_continuous N).measurable (fun p => J_nonneg N p.1 p.2)
    (M := 4 * Real.pi) (by positivity) (.of_forall row) (.of_forall col) ha hb).2
  refine abs_integral_le_integral_abs.trans (le_of_eq_of_le ?_ hs)
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  dsimp only
  rw [abs_mul, abs_mul, abs_of_nonneg (J_nonneg N p.1 p.2), Real.norm_eq_abs, Real.norm_eq_abs]
  ring

/-- Energy in the three rotations of the polynomial potential. -/
def mixedEnergy (N : ℕ) (X : Sphere → Space) : ℝ :=
  ∑ i, lpNorm (fun z : Sphere => R i (mixedPotential N X) z) 2 σ ^ 2

variable {X : Sphere → Space}

theorem mixedEnergy_bound (N : ℕ) (hX : MemLp X 2 σ) (ht : Tangent (𝕜 := ℝ) X) :
    Real.sqrt (mixedEnergy N X) ≤ 4 * Real.pi * lpNorm X 2 σ := by
  let a := angularCoeff X
  let b (i : Fin 3) (z : Sphere) := R i (mixedPotential N X) z
  have ha (i : Fin 3) : MemLp (a i) 2 σ := angularCoeff_memLp hX i
  have hb (i : Fin 3) : MemLp (b i) 2 σ := ((mixedPotential_poly N hX).rot i).memLp
  have hE : mixedEnergy N X ≤ (4 * Real.pi * lpNorm X 2 σ) * Real.sqrt (mixedEnergy N X) := by
    calc
      _ = ∑ i, ∫ p : Sphere × Sphere, b i p.1 * a i p.2 * J N p.1 p.2 ∂pairMeasure :=
        mixed_energy N hX
      _ ≤ ∑ i, 4 * Real.pi * lpNorm (b i) 2 σ * lpNorm (a i) 2 σ :=
        Finset.sum_le_sum fun i _ => (le_abs_self _).trans (J_schur N (hb i) (ha i))
      _ = 4 * Real.pi * ∑ i, lpNorm (b i) 2 σ * lpNorm (a i) 2 σ := by
        simp only [mul_assoc, Finset.mul_sum]
      _ ≤ 4 * Real.pi * (Real.sqrt (mixedEnergy N X) *
            Real.sqrt (∑ i, lpNorm (angularCoeff X i) 2 σ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i => lpNorm (b i) 2 σ) (fun i => lpNorm (a i) 2 σ)) (by positivity)
      _ = _ := by
        rw [angularCoeff_energy hX ht, Real.sqrt_sq lpNorm_nonneg]
        ring
  rcases (Real.sqrt_nonneg (mixedEnergy N X)).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (by positivity) lpNorm_nonneg
  · apply le_of_mul_le_mul_right _ hp
    rw [← sq, Real.sq_sqrt (show 0 ≤ mixedEnergy N X by unfold mixedEnergy; positivity)]
    exact hE

/-- **Lemma 80.63** (`st:p1-sphere:density`). The same bound holds at `N = 0`,
where `F` is the empty sum. The tangency assumption is almost everywhere. -/
theorem mixedForm_bound (N : ℕ) (hX : MemLp X 2 σ) (ht : Tangent (𝕜 := ℝ) X) :
    |mixedForm N X| ≤ 4 * Real.pi * lpNorm X 2 σ ^ 2 := by
  let a := angularCoeff X
  let b (i : Fin 3) (z : Sphere) := R i (mixedPotential N X) z
  have ha (i : Fin 3) : MemLp (a i) 2 σ := angularCoeff_memLp hX i
  have hb (i : Fin 3) : MemLp (b i) 2 σ := ((mixedPotential_poly N hX).rot i).memLp
  rw [mixedForm_pairing N hX]
  calc
    _ ≤ ∑ i, |∫ z, a i z * b i z ∂σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, lpNorm (a i) 2 σ * lpNorm (b i) 2 σ :=
      Finset.sum_le_sum fun i _ => abs_integral_mul_le (ha i) (hb i)
    _ ≤ Real.sqrt (∑ i, lpNorm (angularCoeff X i) 2 σ ^ 2) * Real.sqrt (mixedEnergy N X) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => lpNorm (a i) 2 σ)
        (fun i => lpNorm (b i) 2 σ)
    _ ≤ lpNorm X 2 σ * (4 * Real.pi * lpNorm X 2 σ) := by
      rw [angularCoeff_energy hX ht, Real.sqrt_sq lpNorm_nonneg]
      exact mul_le_mul_of_nonneg_left (mixedEnergy_bound N hX ht) lpNorm_nonneg
    _ = _ := by ring

end Curvature.Angular
