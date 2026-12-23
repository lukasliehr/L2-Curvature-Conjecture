import Curvature.Recovery.ForcingClasses.Products
import Curvature.Recovery.TimeWord.Several

/-!
# Products of fields and corrections for time letters

Preparation of Lemma `st:fd178-1:frame`. The products of factors `d^h X` with a lower bound for the
number of factors, an upper bound for the number of exceptional factors and a fixed total degree
are stable under products and spatial letters. The corrections for one or two time letters in front
of a spatial word on `B` are products of this kind with at least two factors. For one time letter
none of the factors is exceptional, and for two time letters at most one is.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (D Mat Setting)
open ForcingClasses (factor_derive factorProducts factorProducts_smooth)
open LapseWords (dW)
open TimeWord (Coefficient factors timeProducts)

namespace Generators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {B : Fin 3 → M → Mat}

/-! ### Products of fields -/

variable (C B) in
/-- The products of at least `k` factors `d^h X` of total degree `n` with at most `e` exceptional
factors. The field `B` occurs only with `h ≥ 1`. -/
def fieldProducts (k e n : ℕ) : Set (M → ℝ) :=
  {f | ∃ L : List (Field × ℕ), k ≤ L.length ∧ (∀ x ∈ L, x.1 = .B → 1 ≤ x.2) ∧
    (L.map fun x => x.1.degree + x.2).sum = n ∧ (L.countP fun x => x.1.exceptional) ≤ e ∧
      f ∈ factorProducts C B L}

theorem higherProducts_eq (m : ℕ) : higherProducts C B m = fieldProducts C B 3 1 (m + 3) := rfl

theorem fieldProducts_mono {k k' e e' n : ℕ} (hk : k' ≤ k) (he : e ≤ e') :
    fieldProducts C B k e n ⊆ fieldProducts C B k' e' n := by
  rintro f ⟨L,h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨L,hk.trans h₁,h₂,h₃,h₄.trans he,h₅⟩

theorem fieldProducts_single (x : Field) {h n e : ℕ} (hB : x = .B → 1 ≤ h) (hn : x.degree + h = n)
    (he : x.exceptional = true → 1 ≤ e) {f : M → ℝ} (hf : f ∈ jets C h (x.entries C B)) :
    f ∈ fieldProducts C B 1 e n := by
  refine ⟨[(x,h)],le_rfl,by simpa using hB,by simpa using hn,?_,?_⟩
  · by_cases hx : x.exceptional = true
    · simpa [hx] using he hx
    · simp [hx]
  · rw [factorProducts,List.map_singleton,List.prod_singleton]
    exact hf

theorem fieldProducts_mul {k k' e e' n n' : ℕ} {f f' : M → ℝ} (hf : f ∈ fieldProducts C B k e n)
    (hf' : f' ∈ fieldProducts C B k' e' n') :
    f * f' ∈ fieldProducts C B (k + k') (e + e') (n + n') := by
  obtain ⟨L,h₁,h₂,h₃,h₄,h₅⟩ := hf
  obtain ⟨L',h₁',h₂',h₃',h₄',h₅'⟩ := hf'
  refine ⟨L ++ L',?_,fun x hx => (List.mem_append.mp hx).elim (h₂ x) (h₂' x),?_,?_,?_⟩
  · rw [List.length_append]
    omega
  · rw [List.map_append,List.sum_append,h₃,h₃']
  · rw [List.countP_append]
    omega
  · rw [factorProducts,List.map_append,List.prod_append]
    exact mul_mem_mul h₅ h₅'

/-- The product of two lists of products of fields. -/
theorem lists_product {k k' e e' n n' N N' k₀ e₀ n₀ : ℕ} {F G : M → ℝ}
    (hF : F ∈ lists (fieldProducts C B k e n) N 1)
    (hG : G ∈ lists (fieldProducts C B k' e' n') N' 1)
    (hk : k₀ ≤ k + k') (he : e + e' ≤ e₀) (hn : n + n' = n₀) :
    F * G ∈ lists (fieldProducts C B k₀ e₀ n₀) (N * N') 1 := by
  have h := Listed.mul hF hG
  rw [one_mul] at h
  refine Listed.mono h ?_ le_rfl le_rfl
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact hn ▸ fieldProducts_mono hk he (fieldProducts_mul hu hv)

/-- Every factor has degree at least one. -/
theorem length_le_degree {L : List (Field × ℕ)} (h : ∀ x ∈ L, x.1 = .B → 1 ≤ x.2) :
    L.length ≤ (L.map fun x => x.1.degree + x.2).sum := by
  have h' := List.length_le_sum_of_one_le (L.map fun x : Field × ℕ => x.1.degree + x.2) (by
    simp only [List.mem_map]
    rintro _ ⟨⟨x,r⟩,hx,rfl⟩
    have hr := h _ hx
    cases x <;> simp only [Field.degree,reduceCtorEq,false_implies,true_implies] at hr ⊢ <;> omega)
  rwa [List.length_map] at h'

section Smooth

variable (hB : ∀ l α β, SmoothScalar I fun p => B l p α β)
include hB

theorem fieldProducts_smooth (k e n : ℕ) : ∀ f ∈ fieldProducts C B k e n, SmoothScalar I f := by
  rintro f ⟨L,-,-,-,-,h⟩
  exact factorProducts_smooth hB L f h

/-- A spatial letter on a list of products. -/
theorem fieldProducts_letter {k e n N : ℕ} {F : M → ℝ}
    (h : F ∈ lists (fieldProducts C B k e n) N 1) (i : Fin 3) :
    D I (C.e i.succ) F ∈ lists (fieldProducts C B k e (n + 1)) (N * n) 1 := by
  rw [← one_mul (1:ℝ)]
  refine Listed.bind (fun _ c _ hu => action_sum c fun j => fieldProducts_smooth hB k e n _ (hu j))
    h zero_le_one ?_
  rintro F ⟨L,h₁,h₂,h₃,h₄,h₅⟩
  refine Listed.mono (factor_derive hB i L h₅) ?_ ((length_le_degree h₂).trans h₃.le) le_rfl
  rintro G ⟨L',hL,hG⟩
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hL.spec
  exact ⟨L',h₁.trans g₁.ge,g₂ h₂,by rw [g₃,h₃],g₄.trans_le h₄,hG⟩

end Smooth

/-! ### Corrections for time letters -/

/-- The coefficients of the time rule. -/
theorem value_mem (y : Coefficient) (hy : y.time ≤ 1) :
    y.value C ∈ fieldProducts C B 1 y.time y.weight := by
  obtain ⟨U,e,μ,α,β⟩ := y
  have h₀ : (fun p => C.A 0 p α β) ∈ C.family .time := by
    rw [C.family_time]
    exact ⟨α,β,rfl⟩
  have he : e = 0 ∨ e = 1 := by
    change e ≤ 1 at hy
    omega
  rcases he with rfl | rfl <;> refine Fin.cases ?_ (fun l => ?_) μ
  · exact fieldProducts_single .A₀ nofun (by simp only [Field.degree,Coefficient.weight]; omega)
      nofun ⟨U,rfl,_,h₀,rfl⟩
  · exact fieldProducts_single .A nofun (by simp only [Field.degree,Coefficient.weight]; omega)
      nofun ⟨U,rfl,_,spatialEntry_mem C α β l,rfl⟩
  · exact fieldProducts_single .TA₀ nofun (by simp only [Field.degree,Coefficient.weight]; omega)
      (fun _ => le_rfl) ⟨U,rfl,_,⟨_,h₀,rfl⟩,rfl⟩
  · exact fieldProducts_single .TA nofun (by simp only [Field.degree,Coefficient.weight]; omega)
      nofun ⟨U,rfl,_,⟨_,spatialEntry_mem C α β l,rfl⟩,rfl⟩

theorem factors_mem (x : List Coefficient) (hx : ∀ y ∈ x, y.time ≤ 1) :
    factors (Coefficient.value C) x ∈ fieldProducts C B x.length (x.map Coefficient.time).sum
      (x.map Coefficient.weight).sum := by
  induction x with
  | nil =>
    refine ⟨[],le_rfl,nofun,rfl,le_rfl,?_⟩
    rw [factorProducts,List.map_nil,List.prod_nil]
    exact mem_one.mpr rfl
  | cons y x ih =>
    rw [List.forall_mem_cons] at hx
    rw [TimeWord.factors_cons,List.length_cons,List.map_cons,List.map_cons,List.sum_cons,
      List.sum_cons,add_comm x.length]
    exact fieldProducts_mul (value_mem y hx.1) (ih hx.2)

/-- The receivers `d_V T^c B` with `c ≤ 2`. -/
theorem time_receiver (V : List (Fin 3)) {c : ℕ} (hc : c ≤ 2) (hV : 1 ≤ V.length + c) {f : M → ℝ}
    (hf : f ∈ triple B) : dW C V (C.T^[c] f) ∈ fieldProducts C B 1 (c - 1) (V.length + c) := by
  have he : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases he with rfl | rfl | rfl
  · exact fieldProducts_single .B (fun _ => hV) (Nat.zero_add _) nofun ⟨V,rfl,f,hf,rfl⟩
  · exact fieldProducts_single .TB nofun (Nat.add_comm _ _) nofun ⟨V,rfl,_,⟨f,hf,rfl⟩,rfl⟩
  · exact fieldProducts_single .TTB nofun (Nat.add_comm _ _) (fun _ => le_rfl)
      ⟨V,rfl,_,⟨_,⟨f,hf,rfl⟩,rfl⟩,rfl⟩

/-- The corrections of `b ≤ 2` time letters have at least two factors, and for `b = 1` none of them
is exceptional. -/
theorem timeProducts_subset {f : M → ℝ} (hf : f ∈ triple B) {b n : ℕ} (hb : b ≤ 2) :
    timeProducts C b n f ⊆ fieldProducts C B 2 (b - 1) n := by
  rintro _ ⟨x,V,c,hx,hV,ht,hc,hs,hn,rfl⟩
  have h := fieldProducts_mul (factors_mem (C := C) (B := B) x fun y hy => by
    have := ht y hy
    omega) (time_receiver V (C := C) (by omega) hV hf)
  have hl : 1 ≤ x.length := List.length_pos_iff.mpr hx
  have h' := fieldProducts_mono (k' := 2) (e' := b - 1) (by omega) (by omega) h
  rwa [show (x.map Coefficient.weight).sum + (V.length + c) = n by omega] at h'

end Generators

end Curvature.Recovery
