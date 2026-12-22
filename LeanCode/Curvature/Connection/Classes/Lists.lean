import Curvature.Connection.Classes.Setting
import Mathlib.Topology.Order.Compact

/-!
# Source lists

Definition `st:fd040-1:sources`. A source list is a finite list of tagged
indices and Laurent polynomials. It does not refer to a frame. Evaluation
substitutes the lapse in each polynomial and the component functions for the
indices. The members of a Laurent span are exactly the evaluations of lists.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology LaurentPolynomial
noncomputable section

namespace Curvature.Connection

/-- Finite lists of tagged indices with Laurent coefficients. -/
abbrev SourceList (S : Family) := List (S.Index × ℝ[T;T⁻¹])

namespace FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B) {S : Family}

/-- Evaluation of a source list in a frame algebra. -/
def eval (L : SourceList S) : B := (L.map fun x => E.coef x.2 * E.value S x.1).sum

theorem eval_nil : E.eval ([] : SourceList S) = 0 := rfl

theorem eval_append (L L' : SourceList S) : E.eval (L ++ L') = E.eval L + E.eval L' := by
  simp only [eval, List.map_append, List.sum_append]

theorem eval_mem (L : SourceList S) : E.eval L ∈ E.cls E.laurent S := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact Submodule.smul_mem _ (⟨_, E.coef_mem y.2⟩ : E.laurent) (E.value_mem _ S y.1)

/-- Every member of a Laurent span is the evaluation of a source list. -/
theorem exists_list {x : B} (hx : x ∈ E.cls E.laurent S) : ∃ L : SourceList S, E.eval L = x := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨h, rfl⟩ := hu
    exact ⟨[(h, 1)], by simp [eval]⟩
  | zero => exact ⟨[], rfl⟩
  | add u v _ _ hu hv =>
    obtain ⟨L, rfl⟩ := hu
    obtain ⟨L', rfl⟩ := hv
    exact ⟨L ++ L', E.eval_append L L'⟩
  | smul b u _ hu =>
    obtain ⟨L, rfl⟩ := hu
    obtain ⟨c, hc⟩ := E.mem_laurent.mp b.2
    refine ⟨L.map fun x => (x.1, c * x.2), ?_⟩
    change _ = (b : B) * _
    rw [← hc, eval, eval, ← List.sum_map_mul_left, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x _ => by
      simp only [Function.comp_apply, map_mul, mul_assoc])

end FrameAlgebra

/-! ### Values and suprema of Laurent polynomials -/

/-- The value of a Laurent polynomial at a real number. -/
def evalAt (b : ℝ[T;T⁻¹]) (z : ℝ) : ℝ := b.coeff.sum fun r c => c * z ^ r

theorem evalAt_add (b c : ℝ[T;T⁻¹]) (z : ℝ) : evalAt (b + c) z = evalAt b z + evalAt c z :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem evalAt_monomial (c : ℝ) (r : ℤ) (z : ℝ) :
    evalAt (LaurentPolynomial.C c * LaurentPolynomial.T r) z = c * z ^ r := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.sum_single_index (zero_mul _)

/-- The supremum of the absolute value on the lapse interval `[1/2, 3/2]`. -/
def bound (b : ℝ[T;T⁻¹]) : ℝ := sSup ((fun z => |evalAt b z|) '' Icc (1 / 2) (3 / 2))

theorem abs_evalAt_le (b : ℝ[T;T⁻¹]) {z : ℝ} (hz : z ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    |evalAt b z| ≤ bound b := by
  have hc : ContinuousOn (fun z => |evalAt b z|) (Icc (1 / 2 : ℝ) (3 / 2)) := by
    refine continuous_abs.comp_continuousOn (continuousOn_finsetSum _ fun r _ => ?_)
    exact continuousOn_const.mul (continuousOn_id.zpow₀ r fun x hx => .inl
      (lt_of_lt_of_le (by norm_num) hx.1).ne')
  exact le_csSup (isCompact_Icc.bddAbove_image hc) ⟨z, hz, rfl⟩

theorem bound_nonneg (b : ℝ[T;T⁻¹]) : 0 ≤ bound b :=
  (abs_nonneg _).trans (abs_evalAt_le b (z := 1) (by norm_num))

/-- The sum of the suprema of all coefficients in a list. -/
def weight {S : Family} (L : SourceList S) : ℝ := (L.map fun x => bound x.2).sum

theorem weight_nonneg {S : Family} (L : SourceList S) : 0 ≤ weight L :=
  List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact bound_nonneg _

/-- On the lapse interval the coefficient sum is bounded by the weight. -/
theorem coefficient_sum_le {S : Family} (L : SourceList S) {z : ℝ}
    (hz : z ∈ Icc (1 / 2 : ℝ) (3 / 2)) : (L.map fun x => |evalAt x.2 z|).sum ≤ weight L :=
  List.sum_le_sum fun x _ => abs_evalAt_le x.2 hz

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {S : Family}

/-- Evaluation of a source list on a setting. -/
def eval (L : SourceList S) (p : M) : ℝ :=
  (L.map fun x => evalAt x.2 (lapse I g t p) * C.value S x.1 p).sum

theorem ev_coef (b : ℝ[T;T⁻¹]) (p : M) :
    ev I p (C.algebra.coef b) = evalAt b (lapse I g t p) := by
  induction b using LaurentPolynomial.induction_on' with
  | add b c hb hc => rw [map_add, map_add, evalAt_add, hb, hc]
  | C_mul_T r c =>
    rw [evalAt_monomial, map_mul, C.algebra.coef_C, C.algebra.coef_T, map_mul, C.lapse_zpow,
      AlgHom.commutes]
    rfl

theorem ev_eval (L : SourceList S) (p : M) : ev I p (C.algebra.eval L) = C.eval L p := by
  rw [FrameAlgebra.eval, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => by
    rw [Function.comp_apply, map_mul, C.ev_coef]
    rfl)

theorem eval_eq (L : SourceList S) : (C.algebra.eval L).1 = C.eval L := funext (C.ev_eval L)

theorem smooth_eval (L : SourceList S) : SmoothScalar I (C.eval L) :=
  C.eval_eq L ▸ (C.algebra.eval L).2

/-- The evaluation of a list lies in the Laurent span, for the empty list as well. -/
theorem eval_mem (L : SourceList S) : C.eval L ∈ C.cls C.laurent S :=
  C.eval_eq L ▸ C.cls_laurent (C.algebra.eval_mem L)

/-- A real multiple of a generator is the evaluation of a list with one constant coefficient. -/
theorem eval_const (c : ℝ) (h : S.Index) :
    C.eval [(h, LaurentPolynomial.C c)] = c • C.value S h := by
  funext p
  have hc : evalAt (LaurentPolynomial.C c) (lapse I g t p) = c := by
    have h := evalAt_monomial c 0 (lapse I g t p)
    rwa [LaurentPolynomial.T_zero, mul_one, zpow_zero, mul_one] at h
  simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hc]
  rfl

/-- On the lapse interval a common bound of the generators bounds an
evaluation, with the weight of the list as its constant. -/
theorem abs_eval_le (L : SourceList S) {p : M}
    (hp : lapse I g t p ∈ Icc (1 / 2 : ℝ) (3 / 2)) {b : ℝ} (hb : ∀ h, |C.value S h p| ≤ b) :
    |C.eval L p| ≤ weight L * b := by
  induction L with
  | nil => simp [eval, weight]
  | cons x L ih =>
    have hx : |evalAt x.2 (lapse I g t p) * C.value S x.1 p| ≤ bound x.2 * b := by
      rw [abs_mul]
      exact mul_le_mul (abs_evalAt_le x.2 hp) (hb x.1) (abs_nonneg _) (bound_nonneg _)
    have hw : weight (x :: L) = bound x.2 + weight L := rfl
    change |evalAt x.2 (lapse I g t p) * C.value S x.1 p + C.eval L p| ≤ _
    rw [hw, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hx ih)

end Setting
end Curvature.Connection
