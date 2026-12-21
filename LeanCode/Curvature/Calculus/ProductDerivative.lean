import Curvature.Calculus.ProductDerivative.Step

/-!
# Differentiating coordinate products

For `st:fd190-1:product-derivative`, every ordered derivative admits a
finite expansion independent of the particular fields and open set.
The degree is exact, with the original factor count as a lower bound.
A positive derivative of an inverse entry always has at least one factor.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Calculus.ProductDerivative

open RicciCoordinates (Mat part axis)

variable {O : Set X} {g k : Field} {x : X} {d N : ℕ} {u v : Expression}

theorem HasExpansion.differentiate (hu : HasExpansion d N u) (i : Index) :
    HasExpansion (d+1) N (step i u) := by
  obtain ⟨l,hl,he⟩ := hu
  suffices H : HasExpansion (d+1) N (step i (total l)) by
    refine H.congr ?_
    intro O g k h x hx
    exact DFunLike.congr_fun ((he h).eventuallyEq_of_mem (h.openSet.mem_nhds hx)).fderiv_eq (axis i)
  clear he
  induction l with
  | nil =>
    apply (HasExpansion.zero (d := d+1) (N := N)).congr
    intro O g k h x hx
    unfold step total
    simp [part]
  | cons m l ih =>
    obtain ⟨hd,hN⟩ := hl m (by simp)
    have h₁ := (m.step i).mono hN
    rw [hd] at h₁
    refine (h₁.add (ih fun a ha => hl _ (List.mem_cons_of_mem _ ha))).congr ?_
    intro O g k h x hx
    rw [step,total_cons]
    have hn := h.openSet.mem_nhds hx
    exact part_add (((h.term_smooth m).contDiffAt hn).differentiableAt (by simp))
      (((h.total_smooth l).contDiffAt hn).differentiableAt (by simp)) i

theorem HasExpansion.derivative (hu : HasExpansion d N u) (J : Word) :
    HasExpansion (d+J.length) N (fun g k => ordered J (u g k)) := by
  induction J with
  | nil => exact hu
  | cons i J ih =>
    rw [List.length_cons,← Nat.add_assoc]
    exact ih.differentiate i

/-- This covers an empty product, an empty derivative word and repeated
components. The coefficient polynomial may be constant or zero. -/
theorem Term.derivative (m : Term) (J : Word) :
    HasExpansion (m.degree + J.length) m.factors.length (fun g k => ordered J (m.value g k)) :=
  m.expansion.derivative J

theorem inverse_derivative (J : Word) (hJ : J ≠ []) (a b : Index) :
    HasExpansion J.length 1 (fun g _ => ordered J (fun x => (g x)⁻¹ a b)) := by
  have H (i : Index) : HasExpansion 1 1 (fun g _ => part i (fun x => (g x)⁻¹ a b)) := by
    have H := step_inverse i a b
    unfold step coefficient at H
    simpa only [MvPolynomial.eval_X] using H
  induction J with
  | nil => exact (hJ rfl).elim
  | cons i J ih =>
    cases J with
    | nil => exact H i
    | cons j J => exact (ih (by simp)).differentiate i

end Curvature.Calculus.ProductDerivative
