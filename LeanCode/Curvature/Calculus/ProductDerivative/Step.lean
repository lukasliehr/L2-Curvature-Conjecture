import Curvature.Calculus.ProductDerivative.Expansion

/-!
# One coordinate differentiation of a monomial

Differentiating a coefficient inserts a metric-derivative factor.
Differentiating an existing factor instead places the letter at the
front of its word. Both operations increase the weighted degree by one.

See `st:fd190-1:product-derivative`.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Calculus.ProductDerivative

open RicciCoordinates (Mat part axis)

variable {O : Set X} {g k : Field} {x : X} {d N : ℕ} {u v : Expression}

def step (i : Index) (u : Expression) : Expression := fun g k => part i (u g k)

theorem part_add {f h : X → ℝ} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (i : Index) :
    part i (f+h) x = part i f x + part i h x := by
  rw [part,fderiv_add hf hh]
  rfl

theorem step_inverse (i a b : Index) :
    HasExpansion 1 1 (step i (coefficient (MvPolynomial.X (a,b)))) := by
  let F : Index → Index → Factor := fun p q => ⟨.metric i p q,[]⟩
  let C : Index → Index → Coeff := fun p q => -MvPolynomial.X (a,p) * MvPolynomial.X (q,b)
  let m := fun p q => Term.mk (C p q) [F p q]
  have H (p q : Index) : HasExpansion 1 1 (m p q).value := Term.expansion (m p q)
  refine (HasExpansion.sum Finset.univ (U := fun q => ∑ p, (m p q).value)
    (fun q _ => HasExpansion.sum _ (fun p _ => H p q))).congr ?_
  intro O g k h x hx
  unfold step coefficient
  simp only [MvPolynomial.eval_X,Finset.sum_apply]
  rw [h.inverse_part hx]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
    simp [m,C,Term.value,coefficient,F,Factor.value,Component.value]

theorem step_coefficient (i : Index) (c : Coeff) :
    HasExpansion 1 1 (step i (coefficient c)) := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    apply (HasExpansion.zero (d := 1) (N := 1)).congr
    intro O g k h x hx
    unfold step coefficient
    simp [part]
  | add p q hp hq =>
    refine (hp.add hq).congr ?_
    intro O g k h x hx
    have H := h.openSet.mem_nhds hx
    have hd := ((h.coefficient_smooth p).contDiffAt H).differentiableAt (by simp)
    have he := ((h.coefficient_smooth q).contDiffAt H).differentiableAt (by simp)
    have hadd : coefficient (p+q) g k = coefficient p g k + coefficient q g k := by
      funext y
      simp [coefficient]
    simp only [step,hadd,Pi.add_apply,part_add hd he]
  | mul_X p j hp =>
    have H := hp.mul (HasExpansion.coefficient (MvPolynomial.X j))
    have K := (HasExpansion.coefficient p).mul (step_inverse i j.1 j.2)
    refine (H.add K).congr ?_
    intro O g k h x hx
    have hn := h.openSet.mem_nhds hx
    have hd := ((h.coefficient_smooth p).contDiffAt hn).differentiableAt (by simp)
    have he := ((h.coefficient_smooth (MvPolynomial.X j)).contDiffAt hn).differentiableAt (by simp)
    have hmul : coefficient (p * MvPolynomial.X j) g k =
        coefficient p g k * coefficient (MvPolynomial.X j) g k := by
      funext y
      simp [coefficient]
    unfold step
    rw [hmul]
    exact directional_product_extension hd he (axis i)

theorem Term.step (m : Term) (i : Index) :
    HasExpansion (m.degree + 1) m.factors.length (ProductDerivative.step i m.value) := by
  obtain ⟨c,l⟩ := m
  induction l with
  | nil =>
    have h := (step_coefficient i c).mono (Nat.zero_le _)
    exact h.congr (fun _ _ _ => by rw [ProductDerivative.step,nil_value]; rfl)
  | cons a l ih =>
    let t := Term.mk c l
    have h₁ := (HasExpansion.factor (a.prefix i)).mul t.expansion
    have h₂ := (HasExpansion.factor a).mul ih
    have hn : (Factor.prefix i a).degree + t.degree = (Term.mk c (a::l)).degree + 1 := by
      simp [Factor.degree,Factor.prefix,Term.degree,t]; omega
    have hd : a.degree + ((Term.mk c l).degree + 1) = (Term.mk c (a::l)).degree + 1 := by
      simp [Term.degree,Nat.add_assoc]
    have hl : 1 + t.factors.length = (Term.mk c (a::l)).factors.length := by
      simp [t,Nat.add_comm]
    rw [hn,hl] at h₁
    rw [hd,hl] at h₂
    refine (h₁.add h₂).congr ?_
    intro O g k h x hx
    have hm := h.openSet.mem_nhds hx
    have hf := ((h.factor_smooth a).contDiffAt hm).differentiableAt (by simp)
    have hg := ((h.term_smooth t).contDiffAt hm).differentiableAt (by simp)
    rw [ProductDerivative.step,cons_value]
    exact directional_product_extension hf hg (axis i)

end Curvature.Calculus.ProductDerivative
