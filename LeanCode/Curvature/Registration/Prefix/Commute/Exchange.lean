import Curvature.Registration.Prefix.Commute.Vacuum
import Curvature.ScalarRegion.ConnectionProducts.Jet

/-!
# The Ricci action at arbitrary derivative positions

Lemma 130.12 (`jet:commute`). The fourth curvature slot is raised
literally. Each outside derivative either hits this curvature or the
tensor on which it acts. Each contribution has coefficient one.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Prefix.Commute

open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {O : Set M}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)


open ScalarRegion.ConnectionProducts (derivative_jet)

theorem word_eq {l : Word} {n : ℕ} (h : l.length = n) :
    ∃ J : Fin n → Slot, l = List.ofFn J := by
  subst n
  exact ⟨l.get,(List.ofFn_get _).symm⟩

theorem cons_word {n : ℕ} (J : Fin n → Slot) (a : Slot) :
    List.ofFn (Fin.cons (α := fun _ => Slot) a J) = a :: List.ofFn J := by
  rw [List.ofFn_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]

theorem update_word {n : ℕ} (J : Fin n → Slot) (i : Fin n) (a : Slot) :
    List.ofFn (Function.update J i a) = (List.ofFn J).set i.val a := by
  apply List.ext_getElem
  · simp
  intro j hj hk
  have hh : j < n := by simpa using hj
  by_cases h : i.val = j
  · subst j
    simp
  · have hn : (⟨j,hh⟩ : Fin n) ≠ i := fun e => h (congrArg Fin.val e.symm)
    simp [h,Function.update_of_ne hn]

theorem components_jet (e : Basis Slot ℝ (TangentSpace I p)) {n : ℕ}
    (J : Fin (4+n) → Slot) :
    Tensor.components e 0 _ (hg.jetTensor n p) (Fin.elim0,J) = entries hg e (List.ofFn J) := by
  letI := tangent_finite I p
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,SmoothMetric.jetTensor,
    LinearEquiv.apply_symm_apply,entries_ofFn]
  rfl

theorem action_ofFn (G : Metric) (X Y : Jet) (a b : Slot) {n : ℕ} (J : Fin n → Slot) :
    action G X Y a b (List.ofFn J) =
      ∑ i, ∑ l, ∑ r, G l r * X [a,b,J i,r] * Y (List.ofFn (Function.update J i l)) := by
  unfold action
  refine Fintype.sum_equiv (finCongr (List.length_ofFn (f := J))) _ _ fun i => ?_
  simp only [List.get_eq_getElem,List.getElem_ofFn,update_word,finCongr_apply,Fin.val_cast]
  rfl

omit [FiniteDimensional ℝ E] in
theorem action_rule (G : Metric) (a b : Slot) {l : Word} (hl : 4 ≤ l.length) :
    ProductRule E (fun X Y => action G X Y a b l) := by
  unfold action
  apply ProductRule.sum
  intro i
  apply ProductRule.sum
  intro k
  apply ProductRule.sum
  intro r
  exact ProductRule.coordinate _ le_rfl (by simpa using hl)

include ha

theorem exchange (e : Basis Slot ℝ (TangentSpace I p)) (a b : Slot)
    {l : Word} (hl : 4 ≤ l.length) :
    entries hg e (a::b::l) - entries hg e (b::a::l) =
      action (inverse g e) (entries hg e) (entries hg e) a b l := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨J,rfl⟩ := word_eq hn
  let c := finBasis ℝ E
  have h := Cartan.ricci_jet ha hg c _ e a b J
  rw [Cartan.commutator,derivative_jet ha hg c,derivative_jet ha hg c,map_sub,Pi.sub_apply,
    Tensor.insert_basis,Tensor.insert_basis,Tensor.insert_basis,Tensor.insert_basis] at h
  erw [components_jet hg e (n := n+1+1),components_jet hg e (n := n+1+1)] at h
  simp only [components_jet,cons_word,Cartan.literal_entry,Finset.sum_mul] at h
  rw [action_ofFn]
  simp only [four]
  exact h

theorem adjacent (ho : IsOpen O) (hp : p ∈ O) (e : Basis Slot ℝ (TangentSpace I p))
    (A : Word) (a b : Slot) {l : Word} (hl : 4 ≤ l.length) :
    entries hg e (A ++ a::b::l) - entries hg e (A ++ b::a::l) =
      distribute A fun P Q => action (inverse g e) (pre P (entries hg e))
        (pre Q (entries hg e)) a b l := by
  refine propagate_product ha hg ho (F := fun _ X => X (a::b::l) - X (b::a::l))
    (B := fun G X Y => action G X Y a b l) ?_ (fun G => action_rule G a b hl)
    (fun q _ f => exchange ha hg f a b hl) A p hp e
  intro _ _ _ _ _ h
  exact (h (a::b::l) (by simp; omega)).sub (h (b::a::l) (by simp; omega))

end Curvature.Registration.Prefix.Commute
