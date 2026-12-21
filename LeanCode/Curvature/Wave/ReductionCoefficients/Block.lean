import Curvature.Wave.CoordinateMetric
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The time block of the coordinate wave reduction

Lemma 18.11(4)–(5) (`st:wave:coefficients`). Arrange the gradient by
output component. Each of the m rows contains d spatial values. The
Hilbert sums use the original Euclidean norm on every slot.
-/

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.CoordinateMetric
open Symmetric

abbrev Rows (d m : ℕ) := PiLp 2 (fun _ : Fin m => Eucl d)
abbrev State (d m : ℕ) := WithLp 2 (WithLp 2 (Eucl m × Eucl m) × Rows d m)

variable {d m : ℕ}

/-- The coordinates of the unknown before applying the time block. -/
def state (u v : Eucl m) (q : Rows d m) : State d m :=
  WithLp.toLp 2 (WithLp.toLp 2 (u,v),q)

theorem state_norm_sq (u v : Eucl m) (q : Rows d m) :
    ‖state u v q‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ∑ j, ‖q j‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (‖u‖ ^ 2 + ‖v‖ ^ 2 + ·) (PiLp.norm_sq_eq_of_L2 _ q)

theorem state_cases (x : State d m) : ∃ u v q, x = state u v q :=
  ⟨x.fst.fst,x.fst.snd,x.snd,rfl⟩

/-- The diagonal block with entries `I`, `a I` and `c ⊗ I`. -/
def block (G : Mat (d+1)) (m : ℕ) : State d m →ₗ[ℝ] State d m where
  toFun x := state x.fst.fst (a G • x.fst.snd)
    (WithLp.toLp 2 fun j => toLpLin 2 2 (c G) (x.snd j))
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (smul_add (a G) x.fst.snd y.fst.snd)))
      (PiLp.ext fun j => map_add (toLpLin 2 2 (c G)) (x.snd j) (y.snd j))
  map_smul' t x := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (smul_comm (a G) t x.fst.snd)))
      (PiLp.ext fun j => map_smul (toLpLin 2 2 (c G)) t (x.snd j))

theorem block_component (G : Mat (d+1)) (x : State d m) (j : Fin m) (i : Fin d) :
    (block G m x).snd j i = ∑ k, c G i k * x.snd j k := rfl

theorem block_quadratic (G : Mat (d+1)) (u v : Eucl m) (q : Rows d m) :
    ⟪state u v q, block G m (state u v q)⟫ =
      ‖u‖ ^ 2 + a G * ‖v‖ ^ 2 + ∑ j, (q j).ofLp ⬝ᵥ c G *ᵥ (q j).ofLp := by
  change ⟪u,u⟫ + ⟪v,a G • v⟫ + (∑ j, ⟪q j,toLpLin 2 2 (c G) (q j)⟫) = _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  simp only [inner_eq_dot,Matrix.toLpLin_apply]

theorem block_lower {G : Mat (d+1)} {l : ℝ} (h₁ : l ≤ 1) (ha : l ≤ a G)
    (hc : ∀ v : Eucl d, l * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ c G *ᵥ v.ofLp) (x : State d m) :
    l * ‖x‖ ^ 2 ≤ ⟪x,block G m x⟫ := by
  obtain ⟨u,v,q,rfl⟩ := state_cases x
  rw [block_quadratic,state_norm_sq,mul_add,mul_add,Finset.mul_sum]
  exact add_le_add (add_le_add (mul_le_of_le_one_left (sq_nonneg _) h₁)
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _))) (Finset.sum_le_sum fun _ _ => hc _)

theorem quadratic_upper (A : Mat d) (v : Eucl d) :
    v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ ‖A‖ * ‖v‖ ^ 2 := by
  calc
    _ = ⟪v,toLpLin 2 2 A v⟫ := by rw [inner_eq_dot,toLpLin_apply]
    _ ≤ ‖v‖ * ‖toLpLin 2 2 A v‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec v) (norm_nonneg _)
    _ = _ := by ring

theorem block_upper {G : Mat (d+1)} {L : ℝ} (h₁ : 1 ≤ L) (ha : a G ≤ L)
    (hc : ‖c G‖ ≤ L) (x : State d m) : ⟪x,block G m x⟫ ≤ L * ‖x‖ ^ 2 := by
  obtain ⟨u,v,q,rfl⟩ := state_cases x
  rw [block_quadratic,state_norm_sq,mul_add,mul_add,Finset.mul_sum]
  exact add_le_add (add_le_add (le_mul_of_one_le_left (sq_nonneg _) h₁)
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _))) (Finset.sum_le_sum fun j _ =>
      (quadratic_upper _ _).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))

end Curvature.Wave.CoordinateMetric
