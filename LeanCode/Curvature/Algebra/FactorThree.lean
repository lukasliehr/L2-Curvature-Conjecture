import Curvature.Algebra.Linearity
import Curvature.Algebra.QuadraticTrace
import Curvature.Algebra.Reconstruction
import Curvature.Algebra.Square

/-!
# The factor three in every slot

Lemma 122.6 (`st:cartan-wave:factor-three`), Step 3. We identify the two
time blocks for the diagonal polynomial and apply reconstruction before
polarizing. Finite sums are taken after the identity on the Weyl inputs.
-/

noncomputable section

namespace Curvature.WeylArray

/-- Scalar identity for either of the two blocks. -/
theorem traceFree_identity (A : Block) (i j : Spatial) :
    -((-2 : ℝ) • A) i j + 2 * (2 * A i j - A.trace * delta i j) =
      ((-3 : ℝ) • traceFree ((-2 : ℝ) • A)) i j := by
  simp only [traceFree, Matrix.trace_smul, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, Matrix.one_apply, delta]
  ring

theorem E_P_W {A D : Block} (ha : A.IsSymm) (hd : D.IsSymm)
    (hta : A.trace = 0) (htd : D.trace = 0) :
    E (P (W A D) (W A D)) = (-3 : ℝ) • traceFree ((-2 : ℝ) • X A D) := by
  apply Matrix.ext
  intro i j
  change P (W A D) (W A D) 0 i.succ 0 j.succ = _
  rw [P, B_W ha hd, W_tt, M_time ha hd hta htd, traceFree_identity]

theorem H_P_W {A D : Block} (ha : A.IsSymm) (hd : D.IsSymm)
    (hta : A.trace = 0) (htd : D.trace = 0) :
    H (P (W A D) (W A D)) = (-3 : ℝ) • traceFree ((-2 : ℝ) • Y A D) := by
  apply Matrix.ext
  intro i j
  change P (W A D) (W A D) 0 i.succ (left j) (right j) = _
  rw [P, B_W ha hd, W_ts, M_space ha hd hta htd, traceFree_identity]

theorem diagonal {U : Components} (hu : IsWeyl U) :
    P U U = (-3 : ℝ) • project (B U U) := by
  have hp := reconstruct (P_symm hu.toPairSymm) (ricci_P hu)
  obtain ⟨eq, ha, hd, hta, htd⟩ := hu.decomposition
  rw [hp, project, S_B_self, eq, B_W ha hd, E_W, H_W,
    E_P_W ha hd hta htd, H_P_W ha hd hta htd, W_smul]

/-- **Lemma 122.6** (`st:cartan-wave:factor-three`). Equality as four-arrays
means equality for every component of the two sides. -/
theorem factor_three {U V : Components} (hu : IsWeyl U) (hv : IsWeyl V) :
    symP U V = (-3 : ℝ) • project (B U V) := by
  have sum := diagonal (hu.add hv)
  simp only [P_add_left, P_add_right, B_add_left, B_add_right, project_add,
    project_B_comm V U] at sum
  funext a b c d
  have eval {F G : Components} (h : F = G) := congrArg (fun A => A a b c d) h
  have t := eval sum
  have u := eval (diagonal hu)
  have v := eval (diagonal hv)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, symP] at t u v ⊢
  linarith only [t, u, v]

/-- Arbitrary real coefficients, with hypotheses only on terms in the sum. -/
theorem factor_three_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {U V : ι → Components} (hu : ∀ i ∈ s, IsWeyl (U i)) (hv : ∀ i ∈ s, IsWeyl (V i)) :
    (∑ i ∈ s, c i • symP (U i) (V i)) =
      (-3 : ℝ) • ∑ i ∈ s, c i • project (B (U i) (V i)) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [factor_three (hu i hi) (hv i hi), smul_comm]

/-- Expand the first input *after* applying the identity. The arrays `F i j`
can be arbitrary, and their index sets and coefficients may depend on `i`. -/
theorem factor_three_expand {ι : Type*} {κ : ι → Type*} (s : Finset ι) (c : ι → ℝ)
    {U V : ι → Components} (hu : ∀ i ∈ s, IsWeyl (U i)) (hv : ∀ i ∈ s, IsWeyl (V i))
    (t : (i : ι) → Finset (κ i)) (r : (i : ι) → κ i → ℝ) (F : (i : ι) → κ i → Components)
    (hU : ∀ i ∈ s, U i = ∑ j ∈ t i, r i j • F i j) :
    (∑ i ∈ s, c i • symP (U i) (V i)) =
      (-3 : ℝ) • ∑ i ∈ s, c i • ∑ j ∈ t i, r i j • project (B (F i j) (V i)) := by
  rw [factor_three_sum s c hu hv]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hU i hi, project_B_sum_left]

end Curvature.WeylArray
