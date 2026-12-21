import Curvature.Heat.WeakGradient.Rows
import Curvature.Heat.WeakGradient.Cutoff

/-!
# Limits of compact truncations in the two Hilbert spaces

For `st:heat-a:form-domain`(5), carry out the product rule in the actual
one-form target. The term containing the differential of the multiplier
has an L² majorant depending only on the section, the plane comparison
and the fixed cutoff.
-/

open Filter MeasureTheory
open scoped ENNReal Topology Real

noncomputable section

namespace Curvature.Heat.Plane

open Sobolev (axis)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {c : ℝ}

namespace Comparable

variable (P : Comparable c)

/-- The predicted gradient of `φ F`, in the orthonormal coordinates
of the form target. -/
def weightedGradient (φ : X → ℝ) (F : X → E) (G : X → Rows E) (x : X) : Rows E :=
  (φ x : ℂ) • G x + P.orthogonal x E
    (fun i => (fderiv ℝ φ x (axis i) : ℂ) • F x)

theorem row_weightedGradient (φ : X → ℝ) (F : X → E) (G : X → Rows E) (i : Fin 2) (x : X) :
    P.row (P.weightedGradient φ F G) i x =
      (φ x : ℂ) • P.row G i x + (fderiv ℝ φ x (axis i) : ℂ) • F x := by
  rw [row,weightedGradient,map_add,map_smul,LinearEquiv.symm_apply_apply]
  rfl

theorem norm_weightedGradient_sub_le [FiniteDimensional ℂ E] {M : ℝ} (hM : 0 ≤ M)
    (F : X → E) (G : X → Rows E) (x : X) {φ : X → ℝ} (hφ : ‖φ x‖ ≤ 1)
    (hd : ∀ i : Fin 2, ‖fderiv ℝ φ x (axis i)‖ ≤ M) :
    ‖P.weightedGradient φ F G x - G x‖ ≤ 2 * ‖G x‖ + (√(c * 2) * M) * ‖F x‖ := by
  let z (i : Fin 2) := (fderiv ℝ φ x (axis i) : ℂ) • F x
  have hz : ‖P.orthogonal x E z‖ ≤ (√(c * 2) * M) * ‖F x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    refine (P.form_comparison x z).2.trans ?_
    have hsum : ∑ i, ‖z i‖ ^ 2 ≤ ∑ _ : Fin 2, (M * ‖F x‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ?_
      dsimp only [z]
      rw [norm_smul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hd i) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left hsum P.pos.le).trans_eq ?_
    simp only [Fin.sum_univ_two,mul_pow,Real.sq_sqrt (show 0 ≤ c * 2 from mul_nonneg P.pos.le (by norm_num))]
    ring
  have hh : ‖(φ x : ℂ) • G x‖ ≤ ‖G x‖ := by
    rw [norm_smul,Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) hφ
  exact (norm_sub_le _ _).trans ((add_le_add_left
    ((norm_add_le _ _).trans (add_le_add hh hz)) _).trans_eq (by ring))

end Comparable

namespace Exhaustion

variable (P : Comparable c)

theorem tendsto_value (F : Lp E 2 P.μ) (v : ℕ → Lp E 2 P.μ)
    (h : ∀ n, ⇑(v n) =ᵐ[P.μ] fun x => (χ n x : ℂ) • F x) : Tendsto v atTop (𝓝 F) := by
  refine tendsto_of_tail v F ((Lp.memLp F).norm.const_mul 2) fun n => ?_
  filter_upwards [h n] with x hx
  rw [hx]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Complex.norm_real,two_mul]
    exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) (bound n x)) _
  · intro hx'
    rw [(plateau hx').1,Complex.ofReal_one,one_smul]

theorem tendsto_gradient [FiniteDimensional ℂ E] (F : Lp E 2 P.μ) (G : Lp (Rows E) 2 P.μ)
    (v : ℕ → Lp (Rows E) 2 P.μ)
    (h : ∀ n, ⇑(v n) =ᵐ[P.μ] P.weightedGradient (χ n) F G) :
    Tendsto v atTop (𝓝 G) := by
  obtain ⟨M,hM,hd⟩ := derivative_bound
  refine tendsto_of_tail v G (((Lp.memLp G).norm.const_mul 2).add
    ((Lp.memLp F).norm.const_mul (√(c * 2) * M))) fun n => ?_
  filter_upwards [h n] with x hx
  rw [hx]
  refine ⟨P.norm_weightedGradient_sub_le hM _ _ _ (bound n x) (hd n x),?_⟩
  intro hx'
  obtain ⟨he,hz⟩ := plateau hx'
  simp [Comparable.weightedGradient,he,hz]
  rfl

end Exhaustion
end Curvature.Heat.Plane
