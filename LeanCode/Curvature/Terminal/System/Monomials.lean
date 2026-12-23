import Curvature.Calculus.ProductDerivative.Expansion
import Curvature.Geometry.RicciPolynomial.Degree

/-!
# Products of first derivatives of the metric

For `st:terminal-all:system`. An expression with a certified bidegree is
a finite list of products of first derivatives of the metric entries.
The coefficients are polynomials in the entries of the inverse matrix.
The list depends on the expression alone, so it serves for every metric.
-/

open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.System

open Calculus.ProductDerivative
open RicciCoordinates (Mat Jet Bidegree grad)

/-- Each product has exactly `n` factors, all of the form `∂ᵢ g_{pq}`. -/
def MetricProducts (n : ℕ) (l : List Term) : Prop :=
  ∀ m ∈ l, m.factors.length = n ∧ ∀ a ∈ m.factors, ∃ i p q, a = ⟨.metric i p q,[]⟩

variable {n r : ℕ} {l l' : List Term}

theorem MetricProducts.append (h : MetricProducts n l) (h' : MetricProducts n l') :
    MetricProducts n (l ++ l') := fun m hm =>
  (List.mem_append.mp hm).elim (h m) (h' m)

theorem MetricProducts.expansion (h : MetricProducts n l) : HasExpansion n n (total l) := by
  refine HasExpansion.of_list fun m hm => ⟨?_,(h m hm).1.ge⟩
  have hd : ∀ a ∈ m.factors.map Factor.degree, a = 1 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,p,q,rfl⟩ := (h m hm).2 b hb
    rfl
  rw [Term.degree,List.sum_eq_card_nsmul _ 1 hd,List.length_map,(h m hm).1,smul_eq_mul,mul_one]

private theorem total_append (l l' : List Term) (g k : Field) (x : X) :
    total (l ++ l') g k x = total l g k x + total l' g k x := by
  simp only [total,List.map_append,List.sum_append]

/-- Multiply the coefficient by a number. -/
def scaleTerm (a : ℝ) (m : Term) : Term := ⟨MvPolynomial.C a * m.coeff,m.factors⟩

private theorem total_scale (a : ℝ) (l : List Term) (g k : Field) (x : X) :
    total (l.map (scaleTerm a)) g k x = a * total l g k x := by
  induction l with
  | nil => simp [total]
  | cons m l ih =>
    rw [List.map_cons,total_cons,total_cons,Pi.add_apply,Pi.add_apply,ih,mul_add]
    refine congrArg (· + _) ?_
    simp only [scaleTerm,Term.value,coefficient,map_mul,MvPolynomial.eval_C]
    ring

private theorem MetricProducts.scale (h : MetricProducts n l) (a : ℝ) :
    MetricProducts n (l.map (scaleTerm a)) := by
  intro m hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact h b hb

/-- All products of a term of the first list with one of the second. -/
def pairs (l l' : List Term) : List Term := l.flatMap fun a => l'.map a.mul

private theorem total_mul (l l' : List Term) (g k : Field) (x : X) :
    total (pairs l l') g k x = total l g k x * total l' g k x := by
  have hs (a : Term) (l' : List Term) :
      total (l'.map a.mul) g k x = a.value g k x * total l' g k x := by
    induction l' with
    | nil => simp [total]
    | cons b l' ih =>
      rw [List.map_cons,total_cons,total_cons,Pi.add_apply,Pi.add_apply,ih,Term.mul_value,mul_add]
  induction l with
  | nil => simp [total,pairs]
  | cons a l ih =>
    have he : pairs (a::l) l' = l'.map a.mul ++ pairs l l' := rfl
    rw [he,total_append,hs,ih,total_cons,Pi.add_apply,add_mul]

private theorem MetricProducts.mul (h : MetricProducts n l) (h' : MetricProducts r l') :
    MetricProducts (n+r) (pairs l l') := by
  intro m hm
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  refine ⟨?_,fun c hc => (List.mem_append.mp hc).elim ((h a ha).2 c) ((h' b hb).2 c)⟩
  rw [Term.mul,List.length_append,(h a ha).1,(h' b hb).1]

/-- One list represents the expression for every metric at every point. -/
theorem products {m : ℕ} {f : Mat 3 → Jet 3 → ℝ} (hf : Bidegree m n f) :
    ∃ l, MetricProducts n l ∧
      ∀ (g k : Field) (x : X), total l g k x = f (g x)⁻¹ (grad g x) := by
  induction hf with
  | matrix i j =>
    exact ⟨[⟨MvPolynomial.X (i,j),[]⟩],by simp [MetricProducts],
      fun g k x => by simp [total,Term.value,coefficient]⟩
  | jet i j q =>
    refine ⟨[⟨1,[⟨.metric i j q,[]⟩]⟩],by simp [MetricProducts],fun g k x => ?_⟩
    simp only [total,Term.value,coefficient,List.map_cons,List.map_nil,List.sum_singleton,
      List.prod_singleton,map_one,one_mul]
    rfl
  | scale a _ ih =>
    obtain ⟨l,h,he⟩ := ih
    exact ⟨_,h.scale a,fun g k x => by rw [total_scale,he]⟩
  | add _ _ ih ih' =>
    obtain ⟨l,h,he⟩ := ih
    obtain ⟨l',h',he'⟩ := ih'
    exact ⟨_,h.append h',fun g k x => by rw [total_append,he,he']⟩
  | sub _ _ ih ih' =>
    obtain ⟨l,h,he⟩ := ih
    obtain ⟨l',h',he'⟩ := ih'
    exact ⟨_,h.append (h'.scale (-1)),fun g k x => by
      rw [total_append,total_scale,he,he',neg_one_mul]
      exact (sub_eq_add_neg _ _).symm⟩
  | @sum _ _ f _ ih =>
    choose l h he using ih
    exact ⟨_,((h 0).append (h 1)).append (h 2),fun g k x => by
      rw [total_append,total_append,he,he,he]
      exact (Fin.sum_univ_three fun i => f i (g x)⁻¹ (grad g x)).symm⟩
  | mul _ _ ih ih' =>
    obtain ⟨l,h,he⟩ := ih
    obtain ⟨l',h',he'⟩ := ih'
    exact ⟨_,h.mul h',fun g k x => by rw [total_mul,he,he']⟩

/-- The entries of the quadratic array of the Ricci formula. -/
theorem quadratic_products (a b : Fin 3) : ∃ l, MetricProducts 2 l ∧
    ∀ (g k : Field) (x : X), total l g k x = RicciCoordinates.Q (g x)⁻¹ (grad g x) a b :=
  products (RicciCoordinates.Q_degree a b)

/-- The Christoffel symbols. -/
theorem symbol_products (i a b : Fin 3) : ∃ l, MetricProducts 1 l ∧
    ∀ (g k : Field) (x : X), total l g k x = RicciCoordinates.Γ g i a b x :=
  products (RicciCoordinates.G_degree i a b)

end Curvature.Terminal.System
