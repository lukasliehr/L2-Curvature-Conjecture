import Curvature.Registration.Prefix.Commute.Step

/-!
# Position of the contracted derivative

Lemma 130.12 (`jet:commute`). The first list is the derivative of
the traced curvature in the original order. In the second list
`actionList` selects each derivative position from the left. For each
mask the second word is followed by the paired derivative and then
the full replaced suffix. See `adjacent` for the interchange formula
and `crossed_order` for the location of that paired slot.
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

variable (ho : IsOpen O) (hv : hg.VacuumOn O) (hp : p ∈ O) (e : Basis Slot ℝ (TangentSpace I p))

include ha in
theorem wave_component {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    {n : ℕ} (J : Fin (4+n) → Slot) :
    Tensor.components e 0 _ (Cartan.wave ha hg b (hg.jetTensor n) p) (Fin.elim0,J) =
      trace (inverse g e) (entries hg e) (List.ofFn J) := by
  rw [Cartan.wave_entry,derivative_jet ha hg b,derivative_jet ha hg b]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  erw [components_jet hg e (n := n+1+1),cons_word,cons_word]
  rfl

/-- An adjacent interchange uses one term per split and per original
lower slot. Each term contracts a single pair by the inverse Gram matrix. -/
theorem interchange_count (A l : Word) (hl : 4 ≤ l.length)
    (S : Fin A.length → Bool) (t : Fin l.length) (i : Slot) :
    Fintype.card ((Fin A.length → Bool) × Fin l.length) = 2^A.length * l.length ∧
    (pick A S).length + ((pick A (opposite S) ++ l.set t.val i).length - 4) =
      (A.length+2+l.length-4)-2 := by
  constructor
  · simp
  · have hh := pick_length A S
    rw [List.length_append,List.length_set]
    omega

/-- The paired derivative is after the entire complementary word and
before the replaced suffix. Its slot number starts at zero. -/
theorem paired_position (A E : Word) (S : Fin A.length → Bool) (t : Fin E.length)
    (ν l : Slot) :
    let Q := pick A (opposite S)
    (Q ++ ν :: E.set t.val l).getD (A.length - (pick A S).length) 0 = ν := by
  have hh := pick_length A S
  rw [show A.length - (pick A S).length = (pick A (opposite S)).length by omega]
  generalize pick A (opposite S) = B
  dsimp only
  clear hh
  induction B with
  | nil => rfl
  | cons i B ih => exact ih

include ha ho hv hp

theorem telescope (A I : Word) (a b c d : Slot) :
    trace (inverse g e) (pre A (entries hg e)) (I ++ [a,b,c,d]) =
      trace (inverse g e) (pre (A ++ I) (entries hg e)) [a,b,c,d] +
        actionList (inverse g e) (entries hg e) [a,b,c,d] A I := by
  induction I generalizing A with
  | nil => simp [actionList]
  | cons i l ih =>
    have h := commuted_step ha hg ho hv hp e A i (l := l ++ [a,b,c,d]) (by simp)
    rw [List.cons_append,actionList,sub_eq_iff_eq_add.mp h,ih]
    simp only [List.append_assoc,List.singleton_append]
    ring

theorem commute (I : Word) (a b c d : Slot) :
    trace (inverse g e) (entries hg e) (I ++ [a,b,c,d]) =
      productList (inverse g e) (entries hg e) I a b c d +
      actionList (inverse g e) (entries hg e) [a,b,c,d] [] I := by
  have he := telescope ha hg ho hv hp e [] I a b c d
  rw [List.nil_append,commuted_base ha hg ho hv hp e] at he
  exact he

theorem wave_lists {ι : Type*} [Fintype ι] [DecidableEq ι] (c₀ : Basis ι ℝ E)
    {n : ℕ} (J : Fin (4+n) → Slot) (A : Word) (a b c d : Slot)
    (hJ : List.ofFn J = A ++ [a,b,c,d]) :
    Tensor.components e 0 _ (Cartan.wave ha hg c₀ (hg.jetTensor n) p) (Fin.elim0,J) =
      productList (inverse g e) (entries hg e) A a b c d +
      actionList (inverse g e) (entries hg e) [a,b,c,d] [] A := by
  rw [wave_component ha hg e c₀,hJ,commute ha hg ho hv hp e]

end Curvature.Registration.Prefix.Commute
