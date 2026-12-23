import Curvature.Connection.Classes.Setting
import Curvature.Connection.Words.Products
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Ordered derivatives of products and of powers of the lapse

Lemma `st:fm176-1:ordered`. The rule `d_i n = n a_i` gives `d_i n^λ = λ n^λ a_i`. A further
letter of a word either hits the power and creates a factor `a_i`, or it is prepended to the
word of one existing factor. This recursion does not refer to the frame, the lapse or the
exponent. It gives one list of terms for each word, with at most `j!` entries for length `j`.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology Nat
noncomputable section

namespace Curvature.Recovery.LapseWords

open Connection (FrameAlgebra Setting ev ev_apply smoothAlgebra derivation)
open Connection.Words (word word_nil word_cons composite word_composite composite_smooth)

/-- The product `∏ d_{J_ν} a_{b_ν}`, as the list of the pairs `(J_ν,b_ν)`. -/
abbrev Term := List (List (Fin 3) × Fin 3)

/-- The terms with the letter `i` prepended to one of the words. -/
def hits (i : Fin 3) : Term → List Term
  | [] => []
  | y :: x => ((i :: y.1,y.2) :: x) :: (hits i x).map (y :: ·)

/-- The terms after one further derivative. -/
def children (i : Fin 3) (x : Term) : List Term := (([],i) :: x) :: hits i x

/-- The terms of `d_W n^λ`. -/
def terms : List (Fin 3) → List Term
  | [] => [[]]
  | i :: W => (terms W).flatMap (children i)

/-- The sum of the numbers `1 + |J_ν|`. -/
def order (x : Term) : ℕ := (x.map fun y => 1 + y.1.length).sum

/-! ### Counting -/

theorem hits_length (i : Fin 3) (x : Term) : (hits i x).length = x.length := by
  induction x with
  | nil => rfl
  | cons y x ih => rw [hits,List.length_cons,List.length_map,ih,List.length_cons]

theorem mem_hits {i : Fin 3} {x z : Term} (h : z ∈ hits i x) :
    z.length = x.length ∧ order z = order x + 1 := by
  induction x generalizing z with
  | nil => exact absurd h List.not_mem_nil
  | cons y x ih =>
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨rfl,?_⟩
      simp only [order,List.map_cons,List.sum_cons,List.length_cons]
      omega
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      have := ih hw
      simp only [order,List.map_cons,List.sum_cons,List.length_cons] at this ⊢
      omega

theorem mem_terms {W : List (Fin 3)} {x : Term} (h : x ∈ terms W) :
    order x = W.length ∧ x.length ≤ W.length ∧ (W ≠ [] → 1 ≤ x.length) := by
  induction W generalizing x with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl,le_rfl,fun h => absurd rfl h⟩
  | cons i W ih =>
    obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp h
    obtain ⟨h₁,h₂,h₃⟩ := ih hw
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨?_,Nat.succ_le_succ h₂,fun _ => Nat.succ_le_succ (Nat.zero_le _)⟩
      rw [List.length_cons,← h₁]
      simp only [order,List.map_cons,List.sum_cons,List.length_nil]
      omega
    · obtain ⟨h₄,h₅⟩ := mem_hits h
      refine ⟨by rw [h₅,h₁,List.length_cons],h₄.trans_le (h₂.trans (Nat.le_succ _)),
        fun _ => ?_⟩
      rcases w with _ | ⟨y,w⟩
      · exact absurd h List.not_mem_nil
      · exact h₄ ▸ Nat.succ_le_succ (Nat.zero_le _)

theorem length_terms (W : List (Fin 3)) : (terms W).length ≤ W.length ! := by
  induction W with
  | nil => exact le_rfl
  | cons i W ih =>
    have h : ∀ L : List Term, (∀ x ∈ L, x.length ≤ W.length) →
        (L.flatMap (children i)).length ≤ (W.length+1) * L.length := by
      intro L
      induction L with
      | nil => exact fun _ => le_rfl
      | cons x L hL =>
        intro hx
        have h₁ := hL fun z hz => hx z (List.mem_cons_of_mem _ hz)
        have h₂ := hx x List.mem_cons_self
        rw [List.flatMap_cons,List.length_append,children,List.length_cons,hits_length,
          List.length_cons,Nat.mul_succ]
        omega
    refine (h _ fun x hx => (mem_terms hx).2.1).trans ?_
    rw [List.length_cons,Nat.factorial_succ]
    exact Nat.mul_le_mul_left _ ih

/-! ### Values -/

section Values

variable {B : Type*} [CommRing B] [Algebra ℝ B]

/-- The power rule for an integer power of a unit with logarithmic derivative `a`. -/
theorem derivation_zpow (D : Derivation ℝ B B) {n : Bˣ} {a : B} (h : D n = n * a) (r : ℤ) :
    D ((n ^ r : Bˣ) : B) = (r:ℝ) • (((n ^ r : Bˣ) : B) * a) := by
  have hn : (n:B) * ((n⁻¹ : Bˣ) : B) = 1 := n.mul_inv
  have hi : D ((n⁻¹ : Bˣ) : B) = -(((n⁻¹ : Bˣ) : B) * a) := by
    have h₁ : D ((n:B) * ((n⁻¹ : Bˣ) : B)) = 0 := by rw [hn,D.map_one_eq_zero]
    rw [D.leibniz,h,smul_eq_mul,smul_eq_mul] at h₁
    linear_combination ((n⁻¹ : Bˣ) : B) * h₁ -
      (D ((n⁻¹ : Bˣ) : B) + ((n⁻¹ : Bˣ) : B) * a) * hn
  induction r using Int.induction_on with
  | zero => rw [zpow_zero,Units.val_one,D.map_one_eq_zero,Int.cast_zero,zero_smul]
  | succ r ih =>
    rw [zpow_add_one,Units.val_mul,D.leibniz,ih,h]
    simp only [smul_eq_mul,Algebra.smul_def,Int.cast_add,Int.cast_one,map_add,map_one]
    ring
  | pred r ih =>
    rw [zpow_sub_one,Units.val_mul,D.leibniz,ih,hi]
    simp only [smul_eq_mul,Algebra.smul_def,Int.cast_sub,Int.cast_one,map_sub,map_one]
    ring

variable (D : Fin 3 → Derivation ℝ B B) (a : Fin 3 → B)

/-- The value of a term. -/
def value (x : Term) : B := (x.map fun y => word D y.1 (a y.2)).prod

theorem derivation_value (i : Fin 3) (x : Term) :
    D i (value D a x) = ((hits i x).map (value D a)).sum := by
  induction x with
  | nil => exact (D i).map_one_eq_zero
  | cons y x ih =>
    have h (z : Term) : value D a (y :: z) = word D y.1 (a y.2) * value D a z := List.prod_cons
    rw [h,(D i).leibniz,ih,hits,List.map_cons,List.sum_cons,List.map_map]
    have he : (value D a ∘ fun z => y :: z) = fun z => word D y.1 (a y.2) * value D a z :=
      funext h
    rw [he,List.sum_map_mul_left,smul_eq_mul,smul_eq_mul,add_comm]
    refine congrArg (· + _) ((mul_comm _ _).trans ?_)
    exact List.prod_cons.symm

/-- The ordered derivatives of an integer power in terms of the logarithmic derivatives. -/
theorem word_zpow {n : Bˣ} (h : ∀ i, D i n = n * a i) (r : ℤ) (W : List (Fin 3)) :
    word D W ((n ^ r : Bˣ) : B) = ((terms W).map fun x =>
      (r:ℝ) ^ x.length • (((n ^ r : Bˣ) : B) * value D a x)).sum := by
  set f : Term → B := fun x => (r:ℝ) ^ x.length • (((n ^ r : Bˣ) : B) * value D a x) with hf
  have hs (i : Fin 3) (x : Term) : D i (f x) = ((children i x).map f).sum := by
    have h₁ : ((hits i x).map f).sum =
        (r:ℝ) ^ x.length • (((n ^ r : Bˣ) : B) * D i (value D a x)) := by
      rw [derivation_value,← List.sum_map_mul_left,List.smul_sum,List.map_map]
      refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
      rw [hf,Function.comp_apply]
      dsimp only
      rw [(mem_hits hz).1]
    rw [children,List.map_cons,List.sum_cons,h₁,hf]
    have h₂ : value D a (([],i) :: x) = a i * value D a x := List.prod_cons
    dsimp only
    rw [h₂,(D i).map_smul,(D i).leibniz,derivation_zpow (D i) (h i) r,List.length_cons]
    simp only [smul_eq_mul,Algebra.smul_def,map_pow,pow_succ,map_mul]
    ring
  have hl (i : Fin 3) (L : List Term) :
      D i ((L.map f).sum) = ((L.flatMap (children i)).map f).sum := by
    induction L with
    | nil => exact map_zero _
    | cons x L ih =>
      rw [List.map_cons,List.sum_cons,map_add,ih,hs,List.flatMap_cons,List.map_append,
        List.sum_append]
  induction W with
  | nil =>
    rw [word_nil,terms,List.map_singleton,List.sum_singleton,hf]
    simp [value]
  | cons i W ih => rw [word_cons,ih,hl,terms]

end Values

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The ordered derivative `d_{i₁} ⋯ d_{i_j}` along the spatial frame. -/
abbrev dW (W : List (Fin 3)) (f : M → ℝ) : M → ℝ := composite I (fun i => C.e i.succ) W f

/-- **Lemma** `st:fm176-1:ordered`, first formula. Each factor receives the subword at its
positions, in the original order. -/
theorem product_words {h : ℕ} (W : List (Fin 3)) (f : Fin h → M → ℝ)
    (hf : ∀ ν, SmoothScalar I (f ν)) (p : M) :
    dW C W (fun q => ∏ ν, f ν q) p =
      ∑ σ : Fin W.length → Fin h, ∏ ν, dW C (Connection.Words.part W σ ν) (f ν) p :=
  Connection.Words.ordered_products (fun i => C.smooth i.succ) W f hf p

/-- The value of a term at a point of a foliation. -/
def termValue (x : Term) (p : M) : ℝ := (x.map fun y => dW C y.1 (C.a y.2) p).prod

/-- **Lemma** `st:fm176-1:ordered`, second formula. The list `terms W` depends only on the
word. By `mem_terms` and `length_terms` it has at most `j!` entries for `j = |W|`, and for a
nonempty word every entry has `1 ≤ s ≤ j` factors of total order `j`. -/
theorem lapse_words (r : ℤ) (W : List (Fin 3)) (p : M) :
    dW C W (fun q => lapse I g t q ^ r) p = ((terms W).map fun x =>
      (r:ℝ) ^ x.length * lapse I g t p ^ r * termValue C x p).sum := by
  have h := congrArg (ev I p) (word_zpow C.algebra.d C.algebra.a C.algebra.lapse r W)
  have ha (b : Fin 3) : (C.algebra.a b).1 = C.a b := funext fun q => (C.temporal_boost b q).2.1
  have hw (J : List (Fin 3)) (f : smoothAlgebra I M) :
      ev I p (word C.algebra.d J f) = dW C J f.1 p :=
    congrFun (word_composite (e := fun i : Fin 3 => C.e i.succ) (fun i => C.smooth i.succ) J f) p
  have hn : ((C.algebra.n ^ r : (smoothAlgebra I M)ˣ) : smoothAlgebra I M).1 =
      fun q => lapse I g t q ^ r := funext (C.lapse_zpow r)
  rw [hw,hn] at h
  rw [h,map_list_sum,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  have hv : ev I p (value C.algebra.d C.algebra.a x) = termValue C x p := by
    rw [value,map_list_prod,List.map_map,termValue]
    refine congrArg List.prod (List.map_congr_left fun y _ => ?_)
    rw [Function.comp_apply,hw,ha]
  rw [Function.comp_apply,map_smul,map_mul,hv,C.lapse_zpow,smul_eq_mul,mul_assoc]

/-- The three properties of the terms of a nonempty word. -/
theorem ordered_terms {W : List (Fin 3)} (hW : W ≠ []) : (terms W).length ≤ W.length ! ∧
    ∀ x ∈ terms W, 1 ≤ x.length ∧ x.length ≤ W.length ∧
      (x.map fun y => 1 + y.1.length).sum = W.length :=
  ⟨length_terms W,fun _ hx => ⟨(mem_terms hx).2.2 hW,(mem_terms hx).2.1,(mem_terms hx).1⟩⟩

end Setting

end Curvature.Recovery.LapseWords
