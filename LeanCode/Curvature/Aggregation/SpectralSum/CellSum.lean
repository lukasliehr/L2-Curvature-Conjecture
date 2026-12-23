import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# From a signed sum to a norm on one cell

Lemma `st:angular-prefix:cell-sum`. The square of the norm of a finite sum in a complex inner
product space is the sum of the squares plus the sum of `2Re⟨V_i,V_j⟩` over the unordered distinct
pairs, elements of `Sym2` off the diagonal. On the pairs of `E` the double product is at most
`‖V_i‖² + ‖V_j‖²`, and every index occurs in at most `D` of them. On `P` the sum is at most `B`.
-/

open Finset
noncomputable section

namespace Curvature.Aggregation.SpectralSum

variable {I H : Type*}

/-- The sum of a symmetric function over the ordered distinct pairs is twice the sum over the
unordered ones. -/
theorem sum_offDiag_double [DecidableEq I] (s : Finset I) (F : I → I → ℝ)
    (hF : ∀ i j, F i j = F j i) : ∑ o ∈ s.offDiag, F o.1 o.2 =
      ∑ z ∈ s.sym2.filter fun z => ¬z.IsDiag, 2 * Sym2.lift ⟨F,hF⟩ z := by
  have h1 : ∀ o ∈ s.offDiag, s(o.1,o.2) ∈ s.sym2.filter fun z => ¬z.IsDiag := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp h
    exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha,hb⟩,fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩
  rw [← sum_fiberwise_of_maps_to h1]
  refine sum_congr rfl fun z hz => ?_
  induction z with
  | h a b =>
    obtain ⟨h2,h3⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mk_mem_sym2_iff.mp h2
    have hab : a ≠ b := fun h => h3 (Sym2.mk_isDiag_iff.mpr h)
    have h4 : (s.offDiag.filter fun o => s(o.1,o.2) = s(a,b)) = {(a,b),(b,a)} := by
      ext ⟨x,y⟩
      rw [mem_filter,mem_insert,mem_singleton,Sym2.eq_iff,Prod.mk.injEq,Prod.mk.injEq,mem_offDiag]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact ⟨⟨ha,hb,hab⟩,Or.inl ⟨rfl,rfl⟩⟩
        · exact ⟨⟨hb,ha,hab.symm⟩,Or.inr ⟨rfl,rfl⟩⟩
    rw [h4,sum_pair fun h => hab (Prod.mk.inj h).1,Sym2.lift_mk]
    change F a b + F b a = 2 * F a b
    rw [hF b a]
    ring

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem re_inner_swap (V : I → H) (i j : I) :
    (inner ℂ (V i) (V j)).re = (inner ℂ (V j) (V i)).re := by
  rw [← inner_conj_symm,Complex.conj_re]

/-- The function `{i,j} ↦ 2Re⟨V_i,V_j⟩` of the unordered pairs. -/
def doubleRe (V : I → H) : Sym2 I → ℝ :=
  Sym2.lift ⟨fun i j => 2 * (inner ℂ (V i) (V j)).re,
    fun i j => congrArg (2 * ·) (re_inner_swap V i j)⟩

theorem doubleRe_mk (V : I → H) (i j : I) :
    doubleRe V s(i,j) = 2 * (inner ℂ (V i) (V j)).re := rfl

variable [DecidableEq I]

/-- The Gram expansion of the square of the norm of a finite sum. -/
theorem norm_sum_sq (s : Finset I) (V : I → H) : ‖∑ i ∈ s, V i‖ ^ 2 =
    ∑ i ∈ s, ‖V i‖ ^ 2 + ∑ z ∈ s.sym2.filter fun z => ¬z.IsDiag, doubleRe V z := by
  have h1 : ‖∑ i ∈ s, V i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (inner ℂ (V i) (V j)).re := by
    have h2 : ‖∑ i ∈ s, V i‖ ^ 2 = (inner ℂ (∑ i ∈ s, V i) (∑ i ∈ s, V i)).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h2,sum_inner,Complex.re_sum]
    exact sum_congr rfl fun i _ => by rw [inner_sum,Complex.re_sum]
  have h3 : ∑ i ∈ s, ∑ j ∈ s, (inner ℂ (V i) (V j)).re =
      ∑ o ∈ s ×ˢ s, (inner ℂ (V o.1) (V o.2)).re :=
    (sum_product s s fun o => (inner ℂ (V o.1) (V o.2)).re).symm
  rw [h1,h3,← diag_union_offDiag,sum_union (disjoint_diag_offDiag s),sum_diag,
    sum_offDiag_double s (fun i j => (inner ℂ (V i) (V j)).re) (re_inner_swap V)]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  · refine sum_congr rfl fun z _ => ?_
    induction z with
    | h a b => rfl

/-- **Lemma** `st:angular-prefix:cell-sum`. The unordered distinct pairs of the finite index set `s`
are divided into `E` and `P`, at most `D` pairs of `E` contain each index, and the sum of
`2Re⟨V_i,V_j⟩` over `P` is at most `B`. -/
theorem cell_sum (s : Finset I) (V : I → H) {E P : Finset (Sym2 I)} (hd : Disjoint E P)
    (hu : E ∪ P = s.sym2.filter fun z => ¬z.IsDiag) {D B : ℝ}
    (hE : ∀ i ∈ s, ((E.filter fun z => i ∈ z).card : ℝ) ≤ D)
    (hP : ∑ z ∈ P, doubleRe V z ≤ B) :
    ‖∑ i ∈ s, V i‖ ^ 2 ≤ (1 + D) * ∑ i ∈ s, ‖V i‖ ^ 2 + B := by
  have h1 : ∑ z ∈ E, doubleRe V z ≤ ∑ z ∈ E, ∑ l ∈ s, if l ∈ z then ‖V l‖ ^ 2 else 0 := by
    refine sum_le_sum fun z hz => ?_
    have h2 := hu ▸ mem_union_left P hz
    induction z with
    | h a b =>
      obtain ⟨h3,h4⟩ := mem_filter.mp h2
      obtain ⟨ha,hb⟩ := mk_mem_sym2_iff.mp h3
      have hab : a ≠ b := fun h => h4 (Sym2.mk_isDiag_iff.mpr h)
      have h5 : (s.filter fun l => l ∈ s(a,b)) = {a,b} := by
        ext l
        rw [mem_filter,Sym2.mem_iff,mem_insert,mem_singleton]
        refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
        rcases h with rfl | rfl
        exacts [ha,hb]
      rw [← sum_filter,h5,sum_pair hab,doubleRe_mk]
      have h6 : (inner ℂ (V a) (V b)).re ≤ ‖V a‖ * ‖V b‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      nlinarith [sq_nonneg (‖V a‖ - ‖V b‖)]
  have h2 : ∑ z ∈ E, ∑ l ∈ s, (if l ∈ z then ‖V l‖ ^ 2 else 0) ≤ D * ∑ l ∈ s, ‖V l‖ ^ 2 := by
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun l hl => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hE l hl) (by positivity)
  rw [norm_sum_sq,← hu,sum_union hd]
  linarith

end Curvature.Aggregation.SpectralSum
