import Curvature.Atoms.Setting.Fields
import Curvature.Connection.Identities
import Curvature.ProductSlab.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The quadratic commutator coefficient

Lemma `st:fd156-1:quadratic`. The matrix is `R = Π - A^μ A_μ` with `Π = ∑ a_j A_j + S_A` and the
spatial divergence `S_A`. In the vacuum Coulomb frame `S_A` has only the two equal boost blocks
`z_j = ∑ (A_i)_{m0} (A_i)_{mj}`, which finite Cauchy–Schwarz bounds by the square sums of the boost
and rotation entries. The operator norm of a matrix is at most its full square-sum length.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Atoms (connection spatialConnectionSq)
open Connection

section Matrices

/-- The Euclidean operator norm is at most the square-sum length of all entries. -/
theorem operator_squares (B : Mat) : ‖B‖ ^ 2 ≤ squares B := by
  have hs : 0 ≤ squares B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans_eq (Real.sq_sqrt hs)
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  set w : EuclideanSpace ℝ (Fin 4) := Matrix.toEuclideanCLM (𝕜 := ℝ) B v with hw
  have hi (i : Fin 4) : w i = ∑ j, B i j * v j := by
    rw [hw]
    rfl
  change ‖w‖ ≤ _
  rw [← Real.sqrt_sq (norm_nonneg v),← Real.sqrt_mul hs]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,squares,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hi]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The mixed entries of a skew matrix have twice the square sum of the independent entries. -/
theorem operator_upper {B : Mat} (h : Skew B) : ‖B‖ ^ 2 ≤ 2 * upperSquares (lower B) :=
  (operator_squares B).trans_eq (h.squares_eq.1.trans h.squares_eq.2)

/-- The independent entries are the three boost entries and the three rotation entries. -/
theorem upper_split {B : Mat} (h : Skew B) : upperSquares (lower B) =
    (∑ i : Fin 3, B 0 i.succ ^ 2) + (∑ i : Fin 3, ∑ j : Fin 3, B i.succ j.succ ^ 2) / 2 := by
  have h₁ := h.squares_eq.1.trans h.squares_eq.2
  obtain ⟨h₂,-,h₃⟩ := (skew_iff B).mp h
  have h₄ : squares B = 2 * (∑ i : Fin 3, B 0 i.succ ^ 2) +
      ∑ i : Fin 3, ∑ j : Fin 3, B i.succ j.succ ^ 2 := by
    rw [squares,Fin.sum_univ_succ,Fin.sum_univ_succ,h₂]
    simp only [Fin.sum_univ_succ (n := 3) (f := fun j => B (Fin.succ _) j ^ 2),
      Finset.sum_add_distrib,← h₃]
    ring
  linarith

theorem upper_nonneg (B : Mat) : 0 ≤ upperSquares B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

variable {A : Fin 4 → Mat} (hA : ∀ μ, Skew (A μ)) {S : Mat}

/-- The divergence matrix with two equal boost blocks is bounded by the spatial square sum. -/
theorem divergence_norm (hA : ∀ μ, Skew (A μ)) (h₀ : S 0 0 = 0)
    (h₁ : ∀ j : Fin 3, S 0 j.succ = S j.succ 0)
    (h₂ : ∀ j : Fin 3, S 0 j.succ =
      ∑ i : Fin 3, ∑ m : Fin 3, A i.succ m.succ 0 * A i.succ m.succ j.succ)
    (h₃ : ∀ i j : Fin 3, S i.succ j.succ = 0) :
    ‖S‖ ≤ ∑ i : Fin 3, upperSquares (lower (A i.succ)) := by
  let K := ∑ i : Fin 3, ∑ m : Fin 3, A i.succ m.succ 0 ^ 2
  let R := ∑ i : Fin 3, ∑ m : Fin 3, ∑ j : Fin 3, A i.succ m.succ j.succ ^ 2
  have hN : ∑ i : Fin 3, upperSquares (lower (A i.succ)) = K + R / 2 := by
    rw [Finset.sum_div,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (upper_split (hA i.succ)).trans ?_
    exact congrArg (· + _) (Finset.sum_congr rfl fun m _ => by
      rw [((skew_iff _).mp (hA i.succ)).2.2 m])
  have hz (j : Fin 3) : S 0 j.succ ^ 2 ≤
      K * ∑ i : Fin 3, ∑ m : Fin 3, A i.succ m.succ j.succ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun p => A p.1.succ p.2.succ 0) (fun p => A p.1.succ p.2.succ j.succ)
    simp only [Fintype.sum_prod_type] at h
    rwa [h₂ j]
  have hs : squares S = 2 * ∑ j : Fin 3, S 0 j.succ ^ 2 := by
    rw [squares,Fin.sum_univ_succ,Fin.sum_univ_succ,h₀]
    simp only [Fin.sum_univ_succ (n := 3) (f := fun j => S (Fin.succ _) j ^ 2),h₃,← h₁]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,add_zero,
      zero_add]
    ring
  have hr : ∑ j : Fin 3, S 0 j.succ ^ 2 ≤ K * R := by
    refine (Finset.sum_le_sum fun j _ => hz j).trans_eq ?_
    rw [← Finset.mul_sum,Finset.sum_comm]
    exact congrArg (K * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hN]
  refine le_of_sq_le_sq ((operator_squares S).trans ?_) (by positivity)
  rw [hs]
  nlinarith [sq_nonneg (K - R / 2)]

/-- The bound for matrices with the entries of an adapted vacuum Coulomb connection. -/
theorem quadratic_matrix (hA : ∀ μ, Skew (A μ)) {a : Fin 3 → ℝ}
    (ha : ∀ i : Fin 3, A 0 0 i.succ = a i)
    (hS : ‖S‖ ≤ ∑ i : Fin 3, upperSquares (lower (A i.succ))) :
    ‖(∑ i, a i • A i.succ + S) - ∑ μ, (sign μ • A μ) * A μ‖ ≤ 4 *
      (√(∑ i : Fin 3, upperSquares (lower (A i.succ))) + √(upperSquares (lower (A 0)))) ^ 2 := by
  set N := ∑ i : Fin 3, upperSquares (lower (A i.succ))
  set N₀ := upperSquares (lower (A 0))
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => upper_nonneg _
  have hN₀ : 0 ≤ N₀ := upper_nonneg _
  have h₁ : ‖∑ i, a i • A i.succ‖ ≤ √N₀ * √(2 * N) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    · have h : ∑ i, ‖a i‖ ^ 2 = ∑ i : Fin 3, A 0 0 i.succ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [ha,Real.norm_eq_abs,sq_abs]
      rw [h]
      refine le_of_le_of_eq (le_add_of_nonneg_right ?_) (upper_split (hA 0)).symm
      positivity
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => operator_upper (hA i.succ)
  have h₂ : ‖∑ μ, (sign μ • A μ) * A μ‖ ≤ 2 * (N₀ + N) := by
    refine (norm_sum_le _ _).trans ?_
    have h (μ : Fin 4) : ‖(sign μ • A μ) * A μ‖ ≤ 2 * upperSquares (lower (A μ)) := by
      have hs : ‖sign μ‖ = 1 := by
        induction μ using Fin.cases <;> simp
      refine le_trans ?_ (operator_upper (hA μ))
      rw [Matrix.smul_mul,norm_smul,hs,one_mul,sq]
      exact norm_mul_le _ _
    refine (Finset.sum_le_sum fun μ _ => h μ).trans_eq ?_
    rw [← Finset.mul_sum,Fin.sum_univ_succ]
  have h₃ := (norm_sub_le (∑ i, a i • A i.succ + S) (∑ μ, (sign μ • A μ) * A μ)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ hS)) h₂)
  refine h₃.trans ?_
  have h₄ : √(2 * N) ≤ 2 * √N := by
    rw [Real.sqrt_mul zero_le_two]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩)
      (Real.sqrt_nonneg _)
  nlinarith [Real.sq_sqrt hN,Real.sq_sqrt hN₀,Real.sqrt_nonneg N,Real.sqrt_nonneg N₀,
    mul_le_mul_of_nonneg_left h₄ (Real.sqrt_nonneg N₀),
    mul_nonneg (Real.sqrt_nonneg N₀) (Real.sqrt_nonneg N)]

end Matrices

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- The coefficient `R = Π - A^μ A_μ` in mixed matrix indices. -/
def quadraticMatrix (C : Connection.Setting I g t) (p : M) : Mat := C.Pi p - C.squareA p

/-- The bound in every adapted vacuum Coulomb frame. -/
theorem setting_quadratic (C : Connection.Setting I g t) (hv : C.metric.Vacuum) (hc : C.Coulomb)
    (p : M) : ‖quadraticMatrix C p‖ ≤
      4 * (√(spatialConnectionSq C p) + √(upperSquares (connection C 0 p))) ^ 2 := by
  have hA (μ : Fin 4) : Skew (C.A μ p) := C.skew p (C.e μ p)
  have hm := C.vacuum_momentum hv
  obtain ⟨h₀,h₁,h₃⟩ := C.S_entries hc hm p
  have hS : ‖C.S p‖ ≤ ∑ i : Fin 3, upperSquares (lower (C.A i.succ p)) :=
    divergence_norm (A := fun μ => C.A μ p) hA h₀ (fun j => (h₁ j).1) (C.S_products hc hm p) h₃
  have ha (i : Fin 3) : C.A 0 p 0 i.succ = C.a i p := (C.boost_entries p i 0).2.2.1
  exact quadratic_matrix (A := fun μ => C.A μ p) (a := fun i => C.a i p) hA ha hS

end Setting

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- **Lemma** `st:fd156-1:quadratic` on every window of the normal product. -/
theorem Framed.quadratic {S : ℝ} (D : Framed S) (W : Window S) (q : W.J × Angular.Space) :
    ‖quadraticMatrix (D.setting W) q‖ ≤ 4 * (√(spatialConnectionSq (D.setting W) q) +
      √(upperSquares (connection (D.setting W) 0 q))) ^ 2 :=
  setting_quadratic (D.setting W) (D.setting_vacuum W) (D.setting_coulomb W) q

end Curvature.ProductSlab
