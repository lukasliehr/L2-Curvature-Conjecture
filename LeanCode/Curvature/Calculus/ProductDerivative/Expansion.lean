import Curvature.Calculus.ProductDerivative.Basic

/-!
# Finite lists of coordinate products

The operations on expansions preserve the independence of the list
from the chosen coefficients of the metric and second form. In
particular, multiplication concatenates the ordered factor lists.

See `st:fd190-1:product-derivative`.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Calculus.ProductDerivative

open RicciCoordinates (Mat part axis)

variable {O : Set X} {g k : Field} {x : X} {d N : ℕ} {u v : Expression}

theorem Term.expansion (m : Term) :
    HasExpansion m.degree m.factors.length m.value :=
  ⟨[m],by simp,fun _ _ => by simp [total]⟩

namespace HasExpansion

theorem congr (hu : HasExpansion d N u)
    (he : ∀ {O g k}, Data O g k → EqOn (v g k) (u g k) O) : HasExpansion d N v := by
  obtain ⟨l,h₁,h₂⟩ := hu
  exact ⟨l,h₁,fun h => (he h).trans (h₂ h)⟩

theorem zero : HasExpansion d N 0 :=
  ⟨[],by simp,fun _ _ _ => rfl⟩

theorem mono (hu : HasExpansion d N u) {N' : ℕ} (h : N' ≤ N) : HasExpansion d N' u := by
  obtain ⟨l,h₁,h₂⟩ := hu
  exact ⟨l,fun m hm => ⟨(h₁ m hm).1,h.trans (h₁ m hm).2⟩,h₂⟩

theorem add (hu : HasExpansion d N u) (hv : HasExpansion d N v) :
    HasExpansion d N (u+v) := by
  obtain ⟨l,hl,he⟩ := hu
  obtain ⟨m,hm,hf⟩ := hv
  refine ⟨l++m,?_,?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (hl a) (hm a)
  · intro O g k h x hx
    simp only [Pi.add_apply,he h hx,hf h hx,total,List.map_append,List.sum_append]

theorem sum {ι : Type*} (s : Finset ι) {U : ι → Expression}
    (h : ∀ i ∈ s, HasExpansion d N (U i)) : HasExpansion d N (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_list {l : List Term} (h : ∀ m ∈ l, m.degree = d ∧ N ≤ m.factors.length) :
    HasExpansion d N (ProductDerivative.total l) := ⟨l,h,fun _ _ _ => rfl⟩

theorem smooth (hu : HasExpansion d N u) (h : Data O g k) : ContDiffOn ℝ ∞ (u g k) O := by
  obtain ⟨l,_,he⟩ := hu
  exact (h.total_smooth l).congr (he h)

theorem coefficient (c : Coeff) : HasExpansion 0 0 (ProductDerivative.coefficient c) :=
  (Term.expansion ⟨c,[]⟩).congr (fun _ _ _ => by rw [nil_value])

theorem factor (a : Factor) : HasExpansion a.degree 1 a.value := by
  have H := Term.expansion ⟨1,[a]⟩
  have he : (Term.mk 1 [a]).degree = a.degree := by simp [Term.degree]
  rw [he] at H
  exact H.congr (fun _ _ => by simp [Term.value,ProductDerivative.coefficient])

end HasExpansion

def Term.mul (a b : Term) : Term := ⟨a.coeff*b.coeff,a.factors++b.factors⟩

theorem Term.mul_degree (a b : Term) : (a.mul b).degree = a.degree + b.degree := by
  simp [mul,degree]

theorem Term.mul_value (a b : Term) (g k : Field) (x : X) :
    (a.mul b).value g k x = a.value g k x * b.value g k x := by
  simp only [mul,value,coefficient,map_mul,List.map_append,List.prod_append]
  ring

theorem HasExpansion.mul_term (hu : HasExpansion d N u) (m : Term) :
    HasExpansion (d+m.degree) (N+m.factors.length) (u*m.value) := by
  obtain ⟨l,hl,he⟩ := hu
  refine ⟨l.map (·.mul m),?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rw [Term.mul_degree,(hl _ hb).1]
    exact ⟨rfl,by rw [Term.mul,List.length_append]; exact Nat.add_le_add_right (hl _ hb).2 _⟩
  · intro O g k h x hx
    simp only [Pi.mul_apply,he h hx]
    clear he hl
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      rw [List.map_cons,total_cons,total_cons,Pi.add_apply,Pi.add_apply,
        Term.mul_value,add_mul,ih]

theorem HasExpansion.mul {d' N' : ℕ}
    (hu : HasExpansion d N u) (hv : HasExpansion d' N' v) :
    HasExpansion (d+d') (N+N') (u*v) := by
  obtain ⟨l,hl,he⟩ := hv
  suffices H : HasExpansion (d+d') (N+N') (u*total l) from
    H.congr fun h _ hx => congrArg (u _ _ _ * ·) (he h hx)
  clear he
  induction l with
  | nil =>
    apply (HasExpansion.zero (d := d+d') (N := N+N')).congr
    intro O g k h x hx
    simp [total]
  | cons a l ih =>
    have ha := hl a (by simp)
    have H := (hu.mul_term a).mono (Nat.add_le_add_left ha.2 N)
    rw [ha.1] at H
    exact (H.add (ih fun m hm => hl m (List.mem_cons_of_mem _ hm))).congr
      (fun h _ => by simp [total_cons,mul_add])

end Curvature.Calculus.ProductDerivative
