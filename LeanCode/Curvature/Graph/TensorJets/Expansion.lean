import Curvature.Graph.TensorJets.Basic

/-!
# Finite sums and their lists of derivative orders

Distribute all bilinear contractions. In an individual monomial the
two coefficient generators are precisely g and its inverse. Each
other generator is a positive partial of g and contributes one
entry to the order list.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.TensorJets
open Chart (Lin Form IsMetricOn)

inductive Monomial : List ℕ → {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] →
    Family V → Prop where
  | metric : Monomial [] (fun g => g)
  | inv : Monomial [] inverse
  | coord (i : Fin 4) (l : List (Fin 4)) : Monomial [l.length+1] (jet (i::l))
  | map {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {l} {F : Family V}
      (hf : Monomial l F) (L : Lin V W) : Monomial l (fun g x => L (F g x))
  | bilinear {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {l k} {F : Family V} {H : Family W}
      (hf : Monomial l F) (hh : Monomial k H) (B : Lin V (Lin W Y)) :
      Monomial (l++k) (fun g x => B (F g x) (H g x))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {F : Family V}

theorem Monomial.positive {l : List ℕ} (h : Monomial l F) : ∀ a ∈ l, 0 < a := by
  induction h with
  | metric | inv | coord => simp
  | map _ _ ih => exact ih
  | bilinear _ _ _ ih₁ ih₂ =>
    intro a ha
    exact (List.mem_append.mp ha).elim (ih₁ a) (ih₂ a)

structure Term (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) where
  orders : List ℕ
  value : Family V
  mono : Monomial orders value
  total : orders.sum = n

theorem Term.nonempty (T : Term V n) (hn : 0 < n) : T.orders ≠ [] := by
  intro he
  have ht := T.total
  rw [he,List.sum_nil] at ht
  omega

theorem Term.range (T : Term V n) {i : ℕ} (hi : i ∈ T.orders) : 0 < i ∧ i ≤ n := by
  refine ⟨T.mono.positive _ hi,?_⟩
  rw [← T.total]
  suffices ∀ l : List ℕ, i ∈ l → i ≤ l.sum from this _ hi
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons,List.mem_cons]
    rintro (rfl|h)
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem Term.two (T : Term V 2) : T.orders = [2] ∨ T.orders = [1,1] := by
  have hp := T.mono.positive
  have ht := T.total
  generalize T.orders = l at hp ht ⊢
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩ <;> simp at hp ht ⊢ <;> omega

/-- All coefficients and contractions are independent of g, U and x. -/
theorem Formula.expansion (hf : Formula n F) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → Term V n),
      ∀ {g U}, IsMetricOn g U → ∀ x ∈ U, F g x = ∑ i, (T i).value g x := by
  classical
  induction hf with
  | coord l =>
    cases l with
    | nil =>
      exact ⟨Unit,inferInstance,fun _ => ⟨[],_,Monomial.metric,rfl⟩,fun _ _ _ => by simp; rfl⟩
    | cons i l =>
      exact ⟨Unit,inferInstance,fun _ => ⟨_,_,Monomial.coord i l,by simp⟩,fun _ _ _ => by simp⟩
  | inv =>
    exact ⟨Unit,inferInstance,fun _ => ⟨[],_,Monomial.inv,rfl⟩,fun _ _ _ => by simp⟩
  | zero n =>
    exact ⟨Empty,inferInstance,Empty.elim,fun _ _ _ => by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨ι,_,T,hT⟩ := h₁
    obtain ⟨κ,_,W,hW⟩ := h₂
    exact ⟨ι ⊕ κ,inferInstance,Sum.elim T W,fun h x hx => by
      dsimp only
      rw [Fintype.sum_sum_type,hT h x hx,hW h x hx]; rfl⟩
  | map _ L ih =>
    obtain ⟨ι,_,T,hT⟩ := ih
    refine ⟨ι,inferInstance,fun i => ⟨_,_,(T i).mono.map L,(T i).total⟩,?_⟩
    intro g U h x hx
    dsimp only
    rw [hT h x hx,map_sum]
  | bilinear _ _ B h₁ h₂ =>
    obtain ⟨ι,_,T,hT⟩ := h₁
    obtain ⟨κ,_,W,hW⟩ := h₂
    refine ⟨ι × κ,inferInstance,fun i =>
      ⟨_,_,(T i.1).mono.bilinear (W i.2).mono B,by rw [List.sum_append,(T _).total,(W _).total]⟩,?_⟩
    intro g U h x hx
    dsimp only
    rw [Fintype.sum_prod_type,hT h x hx,hW h x hx,map_sum B,sum_apply]
    exact Finset.sum_congr rfl fun i _ => map_sum _ _ _
  | congr _ he ih =>
    obtain ⟨ι,hι,T,hT⟩ := ih
    exact ⟨ι,hι,T,fun h x hx => (he h x hx).trans (hT h x hx)⟩

end Curvature.Graph.TensorJets
