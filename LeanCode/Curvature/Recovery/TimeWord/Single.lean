import Curvature.Recovery.Lists.Operations
import Curvature.Recovery.WordLinear

/-!
# The time derivative of a spatial word

First part of Lemma `st:fm175-1:time-word`. For a word `W` of `n` spatial letters the commutator
`[T,d_W]f` is a sum of products `(∏ d^(r_ν) a) d^b Tf` and `(∏ d^(r_ν) a) d^r R d^(b+1) f`, in which
the orders and the number of coefficients add up to `n`. The proof is an induction on the word. The
derivative of a product of a list of factors replaces one factor at a time, so that the number of
terms satisfies `N₀ = 0` and `N_(n+1) = (n+2) N_n + 4`.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery.TimeWord

open Connection (D Setting ev smoothAlgebra)
open LapseWords (Term dW)

/-! ### Products of lists of factors -/

section Factors

variable {M κ : Type*}

/-- The product of the values of a list of factors. -/
def factors (v : κ → M → ℝ) (x : List κ) (p : M) : ℝ := (x.map fun y => v y p).prod

variable (v : κ → M → ℝ)

theorem factors_cons (y : κ) (x : List κ) : factors v (y :: x) = v y * factors v x :=
  funext fun _ => List.prod_cons

theorem factors_append (x z : List κ) : factors v (x ++ z) = factors v x * factors v z :=
  funext fun p => by
    rw [Pi.mul_apply]
    simp only [factors,List.map_append,List.prod_append]

theorem factors_single (y : κ) : factors v [y] = v y := funext fun _ => List.prod_singleton

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {v} (hv : ∀ y, SmoothScalar I (v y))
include hv

theorem factors_smooth (x : List κ) : SmoothScalar I (factors v x) := by
  induction x with
  | nil => exact (smoothAlgebra I M).one_mem
  | cons y x ih =>
    rw [factors_cons]
    exact (hv y).mul ih

/-- **The product rule for a list of factors.** If the derivative of every factor `y` is a list of
products of factors `z` with `P y z`, then the derivative of the product replaces one factor `y` at
a time by such a list. -/
theorem factors_derive [IsManifold I 1 M] {X : ∀ p : M, TangentSpace I p} {P : κ → List κ → Prop}
    {K : ℕ} (x : List κ)
    (h : ∀ y ∈ x, D I X (v y) ∈ lists {F | ∃ z, P y z ∧ F = factors v z} K 1) :
    D I X (factors v x) ∈ lists {F | ∃ x₁ y x₂ z, x = x₁ ++ y :: x₂ ∧ P y z ∧
      F = factors v (x₁ ++ (z ++ x₂))} (x.length * K) 1 := by
  induction x with
  | nil =>
    have he : D I X (factors v []) = 0 := funext fun p => Connection.action_const 1 p
    rw [he]
    exact lists_zero _ _ _
  | cons y x ih =>
    have he : D I X (factors v (y :: x)) =
        v y * D I X (factors v x) + D I X (v y) * factors v x := by
      rw [factors_cons,add_comm]
      exact funext fun p => Connection.action_mul (hv y) (factors_smooth hv x) p
    rw [he,List.length_cons,Nat.succ_mul]
    refine Listed.add ?_ ?_
    · refine Listed.map (LinearMap.mulLeft ℝ (v y)) 
        (ih fun u hu => h u (List.mem_cons_of_mem _ hu)) ?_
      rintro _ ⟨x₁,u,x₂,z,rfl,hz,rfl⟩
      exact ⟨y :: x₁,u,x₂,z,rfl,hz,(factors_cons v y _).symm⟩
    · refine Listed.map (LinearMap.mulRight ℝ (factors v x)) (h y List.mem_cons_self) ?_
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨[],y,x,z,rfl,hz,(factors_append v z x).symm⟩

end Factors

/-! ### The two classes of products -/

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The products `(∏ d^(r_ν) a) d^b Tf` with `h ≥ 1` coefficients and `∑ (r_ν + 1) + b = n`. The
entry `(U,i)` of the list `x` stands for the coefficient `d_U a_i`. -/
def lapseProducts (n : ℕ) (f : M → ℝ) : Set (M → ℝ) :=
  {F | ∃ (x : Term) (V : List (Fin 3)), 1 ≤ x.length ∧
    (x.map fun y => y.1.length + 1).sum + V.length = n ∧
      F = fun p => (x.map fun y => dW C y.1 (C.a y.2) p).prod * dW C V (C.T f) p}

/-- The products `(∏ d^(r_ν) a) d^r R d^(b+1) f` with `h ≥ 1` coefficients, the last of which is an
entry of `R`, and `∑ (r_ν + 1) + (r + 1) + b = n`. -/
def shiftProducts (n : ℕ) (f : M → ℝ) : Set (M → ℝ) :=
  {F | ∃ (x : Term) (U V : List (Fin 3)) (l j : Fin 3) (b : ℕ), V.length = b + 1 ∧
    (x.map fun y => y.1.length + 1).sum + (U.length + 1) + b = n ∧
      F = fun p => (x.map fun y => dW C y.1 (C.a y.2) p).prod * dW C U (C.R l j) p * dW C V f p}

/-- The number of terms, `N₀ = 0` and `N_(n+1) = (n+2) N_n + 4`. -/
def wordCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 2) * wordCount n + 4

theorem wordCount_mono : Monotone wordCount := monotone_nat_of_le_succ fun n => by
  rw [wordCount]
  nlinarith [Nat.zero_le (n * wordCount n)]

/-- Every coefficient has weight at least one, so there are at most `n` of them. -/
theorem length_le_weight {κ : Type*} (r : κ → ℕ) (x : List κ) :
    x.length ≤ (x.map fun y => r y + 1).sum := by
  induction x with
  | nil => exact le_rfl
  | cons y x ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- The coefficients `d_U a_i`. -/
private def lapse (y : List (Fin 3) × Fin 3) : M → ℝ := dW C y.1 (C.a y.2)

private theorem lapse_smooth (y : List (Fin 3) × Fin 3) : SmoothScalar I (lapse C y) :=
  dW_smooth C y.1 (C.smooth_a y.2)

private theorem weight_split {κ : Type*} (r : κ → ℕ) (x₁ x₂ : List κ) (y z : κ)
    (h : r z = r y + 1) : ((x₁ ++ ([z] ++ x₂)).map r).sum = ((x₁ ++ y :: x₂).map r).sum + 1 := by
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

/-- A spatial letter on a product of the coefficients raises exactly one order by one. -/
private theorem lapse_derive (x : Term) (i : Fin 3) :
    D I (C.e i.succ) (factors (lapse C) x) ∈ lists {F | ∃ z : Term, z.length = x.length ∧
      (z.map fun y => y.1.length + 1).sum = (x.map fun y => y.1.length + 1).sum + 1 ∧
        F = factors (lapse C) z} x.length 1 := by
  have h := factors_derive (X := C.e i.succ) (P := fun y z => z = [(i :: y.1,y.2)]) (K := 1)
    (lapse_smooth C) x fun y _ => 
      Listed.of_mem ⟨_,rfl,(factors_single (lapse C) (i :: y.1,y.2)).symm⟩
  rw [mul_one] at h
  refine lists_mono ?_ le_rfl le_rfl h
  rintro _ ⟨x₁,y,x₂,_,rfl,rfl,rfl⟩
  refine ⟨_,?_,weight_split _ _ _ y (i :: y.1,y.2) rfl,rfl⟩
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

variable {C} {f : M → ℝ} (hf : SmoothScalar I f) {n N : ℕ} {F : M → ℝ}
include hf

theorem products_smooth : ∀ F ∈ lapseProducts C n f ∪ shiftProducts C n f, SmoothScalar I F := by
  rintro _ (⟨x,V,-,-,rfl⟩ | ⟨x,U,V,l,j,b,-,-,rfl⟩)
  · exact (factors_smooth (lapse_smooth C) x).mul (dW_smooth C V (hf.directional (C.smooth 0)))
  · exact ((factors_smooth (lapse_smooth C) x).mul (dW_smooth C U (C.smooth_R l j))).mul
      (dW_smooth C V hf)

/-- A spatial letter on the two classes. -/
theorem products_derive (h : F ∈ lists (lapseProducts C n f ∪ shiftProducts C n f) N 1)
    (i : Fin 3) : D I (C.e i.succ) F ∈
      lists (lapseProducts C (n + 1) f ∪ shiftProducts C (n + 1) f) (N * (n + 1)) 1 := by
  rw [← one_mul (1:ℝ)]
  refine Listed.bind (fun _ c _ hu => action_sum c fun k => products_smooth hf _ (hu k)) h
    zero_le_one ?_
  have hT : SmoothScalar I (C.T f) := hf.directional (C.smooth 0)
  rintro _ (⟨x,V,hx,hn,rfl⟩ | ⟨x,U,V,l,j,b,hV,hn,rfl⟩)
  · have hs := factors_smooth (lapse_smooth C) x
    have he : D I (C.e i.succ) (fun p => factors (lapse C) x p * dW C V (C.T f) p) =
        D I (C.e i.succ) (factors (lapse C) x) * dW C V (C.T f) +
          factors (lapse C) x * dW C (i :: V) (C.T f) :=
      funext fun p => Connection.action_mul hs (dW_smooth C V hT) p
    have h₁ := Listed.map (LinearMap.mulRight ℝ (dW C V (C.T f)))
      (T := lapseProducts C (n + 1) f ∪ shiftProducts C (n + 1) f) (lapse_derive C x i) (by
        rintro _ ⟨z,hz,hw,rfl⟩
        exact .inl ⟨z,V,hz ▸ hx,by omega,rfl⟩)
    have h₂ : factors (lapse C) x * dW C (i :: V) (C.T f) ∈
        lapseProducts C (n + 1) f ∪ shiftProducts C (n + 1) f :=
      .inl ⟨x,i :: V,hx,by rw [List.length_cons]; omega,rfl⟩
    refine he ▸ (h₁.add (Listed.of_mem h₂)).mono subset_rfl ?_ le_rfl
    have := length_le_weight (fun y : List (Fin 3) × Fin 3 => y.1.length) x
    omega
  · have hs := factors_smooth (lapse_smooth C) x
    have hR := dW_smooth C U (C.smooth_R l j)
    have he : D I (C.e i.succ) (fun p => factors (lapse C) x p * dW C U (C.R l j) p * dW C V f p) =
        D I (C.e i.succ) (factors (lapse C) x) * (dW C U (C.R l j) * dW C V f) +
          (factors (lapse C) x * dW C (i :: U) (C.R l j) * dW C V f +
            factors (lapse C) x * dW C U (C.R l j) * dW C (i :: V) f) := by
      funext p
      refine (Connection.action_mul (hs.mul hR) (dW_smooth C V hf) p).trans ?_
      rw [Connection.action_mul hs hR p]
      simp only [Pi.add_apply,Pi.mul_apply]
      change _ = _ + (_ * D I (C.e i.succ) (dW C U (C.R l j)) p * _ +
        _ * D I (C.e i.succ) (dW C V f) p)
      ring
    have h₁ := Listed.map (LinearMap.mulRight ℝ (dW C U (C.R l j) * dW C V f))
      (T := lapseProducts C (n + 1) f ∪ shiftProducts C (n + 1) f) (lapse_derive C x i) (by
        rintro _ ⟨z,hz,hw,rfl⟩
        exact .inr ⟨z,U,V,l,j,b,hV,by omega,funext fun p => (mul_assoc _ _ _).symm⟩)
    have h₂ : factors (lapse C) x * dW C (i :: U) (C.R l j) * dW C V f ∈
        lapseProducts C (n + 1) f ∪ shiftProducts C (n + 1) f :=
      .inr ⟨x,i :: U,V,l,j,b,hV,by rw [List.length_cons]; omega,rfl⟩
    have h₃ : factors (lapse C) x * dW C U (C.R l j) * dW C (i :: V) f ∈
        lapseProducts C (n + 1) f ∪ shiftProducts C (n + 1) f :=
      .inr ⟨x,U,i :: V,l,j,b + 1,by rw [List.length_cons,hV],by omega,rfl⟩
    refine he ▸ (h₁.add ((Listed.of_mem h₂).add (Listed.of_mem h₃))).mono subset_rfl ?_ le_rfl
    have := length_le_weight (fun y : List (Fin 3) × Fin 3 => y.1.length) x
    omega

/-- `[T,d_i]f = a_i Tf + R_i^j d_j f` -/
theorem time_exchange (i : Fin 3) (p : M) : C.T (fun q => C.d f q i) p =
    C.d (C.T f) p i + C.a i p * C.T f p + ∑ j, C.R i j p * C.d f p j := by
  let u : smoothAlgebra I M := ⟨f,hf⟩
  have h := congrArg (ev I p) (C.algebra.time_space i u)
  simp only [map_add,map_mul,map_sum,C.ev_a,C.ev_R] at h
  exact h

/-- **Lemma `st:fm175-1:time-word`, first part.** For a word `W` of `n` spatial letters `[T,d_W]f`
is a sum of at most `N_n` products of the classes `(∏ d^(r_ν) a) d^b Tf` and
`(∏ d^(r_ν) a) d^r R d^(b+1) f` of weight `n`, with coefficients of modulus at most one. By
`length_le_weight` the number `h` of coefficients is at most `n`. For the empty word the commutator
vanishes. -/
theorem time_word (W : List (Fin 3)) : (fun p => C.T (dW C W f) p - dW C W (C.T f) p) ∈
    lists (lapseProducts C W.length f ∪ shiftProducts C W.length f) (wordCount W.length) 1 := by
  have hT : SmoothScalar I (C.T f) := hf.directional (C.smooth 0)
  induction W with
  | nil =>
    have he : (fun p => C.T (dW C [] f) p - dW C [] (C.T f) p) = 0 :=
      funext fun p => sub_self (C.T f p)
    rw [he]
    exact lists_zero _ _ _
  | cons i W ih =>
    set S := lapseProducts C (i :: W).length f ∪ shiftProducts C (i :: W).length f with hS
    set G : M → ℝ := fun p => C.T (dW C W f) p - dW C W (C.T f) p with hG
    have hw := dW_smooth C W hf
    have hw' := dW_smooth C W hT
    have h₁ : D I (C.e i.succ) G ∈ lists S (wordCount W.length * (W.length + 1)) 1 :=
      products_derive hf ih i
    have h₂ : C.a i * G ∈ lists S (wordCount W.length) 1 := by
      refine Listed.map (LinearMap.mulLeft ℝ (C.a i)) ih ?_
      rintro _ (⟨x,V,hx,hn,rfl⟩ | ⟨x,U,V,l,j,b,hV,hn,rfl⟩)
      · refine .inl ⟨([],i) :: x,V,by simp,?_,funext fun p => ?_⟩
        · simp only [List.map_cons,List.sum_cons,List.length_nil,List.length_cons]
          omega
        · rw [List.map_cons,List.prod_cons,mul_assoc]
          rfl
      · refine .inr ⟨([],i) :: x,U,V,l,j,b,hV,?_,funext fun p => ?_⟩
        · simp only [List.map_cons,List.sum_cons,List.length_nil,List.length_cons]
          omega
        · rw [List.map_cons,List.prod_cons,mul_assoc,mul_assoc,← mul_assoc _ (dW C U _ p)]
          rfl
    have h₃ : C.a i * dW C W (C.T f) ∈ S := by
      refine .inl ⟨[([],i)],W,le_rfl,?_,funext fun p => ?_⟩
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
          List.length_cons]
        omega
      · rw [List.map_cons,List.map_nil,List.prod_singleton]
        rfl
    have h₄ : ∑ j, C.R i j * dW C (j :: W) f ∈ lists S 3 1 := by
      refine Listed.sum_fin (k := 3) (N := 1) fun j => Listed.of_mem (.inr
        ⟨[],[],j :: W,i,j,W.length,rfl,?_,funext fun p => ?_⟩)
      · simp only [List.map_nil,List.sum_nil,List.length_nil,List.length_cons]
        omega
      · rw [List.map_nil,List.prod_nil,one_mul]
        rfl
    have he : (fun p => C.T (dW C (i :: W) f) p - dW C (i :: W) (C.T f) p) =
        D I (C.e i.succ) G + C.a i * G + C.a i * dW C W (C.T f) +
          ∑ j, C.R i j * dW C (j :: W) f := by
      funext p
      have h : D I (C.e i.succ) G p = C.d (C.T (dW C W f)) p i - C.d (dW C W (C.T f)) p i :=
        dW_sub C [i] (hw.directional (C.smooth 0)) hw' p
      rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,h,Finset.sum_apply]
      refine (congrArg (· - _) (time_exchange hw i p)).trans ?_
      simp only [hG,Pi.mul_apply]
      change _ + _ + _ - C.d (dW C W (C.T f)) p i = _ + ∑ j, C.R i j p * C.d (dW C W f) p j
      ring
    rw [he]
    refine Listed.mono (Listed.add (Listed.add (Listed.add h₁ h₂) (Listed.of_mem h₃)) h₄)
      subset_rfl ?_ le_rfl
    rw [List.length_cons,wordCount]
    exact le_of_eq (by ring)

end Setting

end Curvature.Recovery.TimeWord
