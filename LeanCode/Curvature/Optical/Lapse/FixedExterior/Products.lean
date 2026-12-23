import Curvature.Calculus.CoordinateProducts.Leibniz

/-!
# Finite products along words and a scalar chain rule

`st:fm133-1:calculus`. A derivative word applied to a finite product
distributes its positions among the factors. The positions of one factor
keep their increasing order. The induction prepends one position, which
joins exactly one factor and precedes the positions that are already there.
-/

open Finset Set
open scoped ContDiff

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Sobolev Mixed

/-- The letters of `w` at the positions sent to `a`, in increasing order of the positions. -/
def letters {A B : Type*} [DecidableEq B] {j : ℕ} (w : Fin j → A) (σ : Fin j → B) (a : B) :
    List A :=
  ((List.finRange j).filter fun i => σ i = a).map w

section Letters
variable {A A' B : Type*} [DecidableEq B] {j : ℕ}

theorem letters_cons (v : A) (w : Fin j → A) (b : B) (σ : Fin j → B) (a : B) :
    letters (Fin.cons v w : Fin (j+1) → A) (Fin.cons b σ : Fin (j+1) → B) a =
      if b = a then v :: letters w σ a else letters w σ a := by
  have h : (((List.finRange j).map Fin.succ).filter fun i : Fin (j+1) =>
      decide ((Fin.cons b σ : Fin (j+1) → B) i = a)).map (Fin.cons v w : Fin (j+1) → A) =
      letters w σ a := by
    rw [List.filter_map, List.map_map]
    rfl
  rw [letters, List.finRange_succ, List.filter_cons]
  by_cases hb : b = a
  · subst hb
    simp only [Fin.cons_zero, decide_true, if_true, List.map_cons]
    rw [h]
  · simp only [Fin.cons_zero, hb, decide_false, if_false, Bool.false_eq_true]
    exact h

theorem letters_map (e : A → A') (w : Fin j → A) (σ : Fin j → B) (a : B) :
    (letters w σ a).map e = letters (e ∘ w) σ a := by
  rw [letters, letters, List.map_map]

theorem letters_length_le (w : Fin j → A) (σ : Fin j → B) (a : B) :
    (letters w σ a).length ≤ j := by
  rw [letters, List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_finRange).le

/-- Every position is used by exactly one factor. -/
theorem sum_letters_length [Fintype B] (w : Fin j → A) (σ : Fin j → B) :
    ∑ a, (letters w σ a).length = j := by
  induction j with
  | zero => simp [letters]
  | succ j ih =>
    have h (a : B) : (letters w σ a).length =
        (letters (Fin.tail w) (Fin.tail σ) a).length + if σ 0 = a then 1 else 0 := by
      conv_lhs => rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail σ, letters_cons]
      split <;> simp
    simp_rw [h, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end Letters

section Product
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set V} {j k : ℕ}

private theorem fderiv_product {f : ι → V → 𝔸} {x : V} (hf : ∀ a, DifferentiableAt ℝ (f a) x)
    (v : V) : fderiv ℝ (fun y => ∏ a, f a y) x v =
      ∑ b, ∏ a, if b = a then fderiv ℝ (f a) x v else f a x := by
  rw [fderiv_finsetProd fun a _ => hf a, _root_.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [_root_.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ b), if_pos rfl]
  congr 1
  exact Finset.prod_congr rfl fun a ha => (if_neg (Finset.ne_of_mem_erase ha).symm).symm

/-- The assignment formula for a word of arbitrary directions. -/
theorem directional_prod {f : ι → V → 𝔸} (hU : IsOpen U) (hf : ∀ a, ContDiffOn ℝ k (f a) U)
    (hj : j ≤ k) (w : Fin j → V) :
    EqOn (directional (List.ofFn w) fun x => ∏ a, f a x)
      (fun x => ∑ σ : Fin j → ι, ∏ a, directional (letters w σ a) (f a) x) U := by
  induction j with
  | zero =>
    intro x _
    simp [letters, directional]
  | succ j ih =>
    intro x hx
    have hs (σ : Fin j → ι) (a : ι) :
        DifferentiableAt ℝ (directional (letters (Fin.tail w) σ a) (f a)) x := by
      have h := directional_contDiffOn (k := 1) (vs := letters (Fin.tail w) σ a) hU (hf a)
        (by have := letters_length_le (Fin.tail w) σ a; omega)
      exact (h.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have he := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      ((ih (Nat.le_of_succ_le hj) (Fin.tail w)).eventuallyEq_of_mem (hU.mem_nhds hx))
    have hd (σ : Fin j → ι) (_ : σ ∈ Finset.univ) : DifferentiableAt ℝ
        (fun y => ∏ a, directional (letters (Fin.tail w) σ a) (f a) y) x :=
      (HasFDerivAt.finsetProd (𝕜 := ℝ) fun a _ => (hs σ a).hasFDerivAt).differentiableAt
    change directional (List.ofFn w) (fun x => ∏ a, f a x) x = _
    rw [List.ofFn_succ]
    change fderiv ℝ (directional (List.ofFn (Fin.tail w)) fun x => ∏ a, f a x) x (w 0) = _
    rw [he, fderiv_fun_sum hd, _root_.sum_apply]
    simp_rw [fderiv_product (hs _)]
    rw [Finset.sum_comm, ← (Fin.consEquiv fun _ : Fin (j+1) => ι).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ =>
      Finset.prod_congr rfl fun a _ => ?_
    have hl := letters_cons (w 0) (Fin.tail w) b σ a
    rw [Fin.cons_self_tail] at hl
    change _ = directional (letters w (Fin.cons b σ : Fin (j+1) → ι) a) (f a) x
    rw [hl]
    split <;> rfl

/-- Leibniz rule for repeated differentiation in one direction. -/
theorem replicate_mul (e : V) {f g : V → 𝔸} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hg : ContDiffOn ℝ k g U) (hj : j ≤ k) :
    EqOn (directional (List.replicate j e) fun x => f x * g x)
      (fun x => ∑ p ∈ antidiagonal j, (j.choose p.1 : 𝔸) *
        (directional (List.replicate p.1 e) f x * directional (List.replicate p.2 e) g x)) U := by
  induction j with
  | zero => intro x _; simp [directional]
  | succ j ih =>
    intro x hx
    have hs {h : V → 𝔸} (hh : ContDiffOn ℝ k h U) {i : ℕ} (hi : i ≤ j) :
        DifferentiableAt ℝ (directional (List.replicate i e) h) x := by
      have h := directional_contDiffOn (k := 1) (vs := List.replicate i e) hU hh
        (by rw [List.length_replicate]; omega)
      exact (h.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have h₁ {p : ℕ × ℕ} (hp : p ∈ antidiagonal j) : p.1 ≤ j := by
      have := Finset.mem_antidiagonal.mp hp; omega
    have h₂ {p : ℕ × ℕ} (hp : p ∈ antidiagonal j) : p.2 ≤ j := by
      have := Finset.mem_antidiagonal.mp hp; omega
    have he := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      ((ih (Nat.le_of_succ_le hj)).eventuallyEq_of_mem (hU.mem_nhds hx))
    change fderiv ℝ (directional (List.replicate j e) fun x => f x * g x) x e = _
    rw [he, fderiv_fun_sum fun p hp =>
      ((hs hf (h₁ hp)).fun_mul (hs hg (h₂ hp))).const_mul _, _root_.sum_apply]
    have h (p : ℕ × ℕ) (hp : p ∈ antidiagonal j) :
        fderiv ℝ (fun y => (j.choose p.1 : 𝔸) * (directional (List.replicate p.1 e) f y *
          directional (List.replicate p.2 e) g y)) x e =
        (j.choose p.1 : 𝔸) * (directional (List.replicate p.1 e) f x *
          directional (List.replicate (p.2+1) e) g x) +
        (j.choose p.2 : 𝔸) * (directional (List.replicate (p.1+1) e) f x *
          directional (List.replicate p.2 e) g x) := by
      rw [fderiv_const_mul ((hs hf (h₁ hp)).fun_mul (hs hg (h₂ hp))),
        fderiv_fun_mul (hs hf (h₁ hp)) (hs hg (h₂ hp))]
      have hc : j.choose p.1 = j.choose p.2 := by
        rw [← Finset.mem_antidiagonal.mp hp]
        exact Nat.choose_symm_add
      rw [← hc]
      simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, List.replicate_succ,
        directional]
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
    exact (Finset.sum_antidiagonal_choose_succ_mul (fun a b =>
      directional (List.replicate a e) f x * directional (List.replicate b e) g x) j).symm

end Product

section Coordinates
variable {d j k m : ℕ} {U : Set (Domain d)} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- `st:fm133-1:calculus`, the derivative of a finite product along a word in the
coordinates. The sum ranges over all assignments of positions to factors. -/
theorem word_product {f : Fin m → Domain d → 𝔸} (hU : IsOpen U)
    (hf : ∀ a, ContDiffOn ℝ k (f a) U) (hj : j ≤ k) (w : Fin j → Fin d) :
    EqOn (directional ((List.ofFn w).map axis) fun x => ∏ a, f a x)
      (fun x => ∑ σ : Fin j → Fin m, ∏ a, directional ((letters w σ a).map axis) (f a) x) U := by
  simp_rw [List.map_ofFn, letters_map]
  exact directional_prod hU hf hj (axis ∘ w)

/-- `st:fm133-1:calculus`, two factors and the word sorted by coordinates. -/
theorem sorted_product {f g : Domain d → 𝔸} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hg : ContDiffOn ℝ k g U) {γ : MultiIndex d} (hγ : (∑ i, γ i) ≤ k) :
    EqOn (derivs axis γ fun x => f x * g x)
      (fun x => ∑ ν ∈ subindices γ, ((∏ i, (γ i).choose (ν i) : ℕ) : 𝔸) *
        derivs axis ν f x * derivs axis (γ-ν) g x) U := by
  intro x hx
  refine (CoordinateProducts.bilinear (ContinuousLinearMap.mul ℝ 𝔸) hU hf hg hγ hx).trans ?_
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [nsmul_eq_mul, mul_assoc]
  rfl

end Coordinates

/-- `st:fm133-1:calculus`, the scalar chain rule in every direction. -/
theorem directional_chain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}
    {f : V → ℝ} {A : ℝ → ℝ} {I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 f U) (hA : ContDiffOn ℝ 1 A I) (hm : MapsTo f U I) {x : V} (hx : x ∈ U)
    (v : V) : fderiv ℝ (A ∘ f) x v = deriv A (f x) * fderiv ℝ f x v := by
  have h₁ := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have h₂ := (hA.contDiffAt (hI.mem_nhds (hm hx))).differentiableAt one_ne_zero
  rw [(h₂.hasDerivAt.hasFDerivAt.comp x h₁.hasFDerivAt).fderiv]
  simp [mul_comm]

end Curvature.Optical.Lapse.FixedExterior
