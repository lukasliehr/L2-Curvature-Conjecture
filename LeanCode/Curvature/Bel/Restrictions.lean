import Curvature.Bel.Phase.Basic

/-!
# Time and optical restrictions of a comparison region

Definition 19.40 (`st:fd021-1:restrictions`). A missing restriction
supplies no index and no integral. The lower time need not be smaller
than the upper time, and the resulting cut can be empty or have no
interior.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

/-- Fixed upper time and two independent optional restrictions. -/
structure Restrictions (R : Region) where
  ell : ℝ
  le_final : ell ≤ R.final
  optical : Option (Phase R × ℝ)
  lower : Option ℝ

namespace Restrictions

abbrev Given {α : Type*} (o : Option α) := {x // o = some x}

instance {α : Type*} (o : Option α) : Subsingleton (Given o) where
  allEq x y := Subtype.ext (Option.some.inj (x.property.symm.trans y.property))

instance {α : Type*} (o : Option α) : Fintype (Given o) := Fintype.ofFinite _

theorem absent {α : Type*} {o : Option α} (ho : o = none) : IsEmpty (Given o) :=
  ⟨fun x => by have he := ho.symm.trans x.property; cases he⟩

theorem absent_sum {α G : Type*} [AddCommMonoid G] {o : Option α} (ho : o = none)
    (F : Given o → G) : ∑ i, F i = 0 := by
  letI := absent ho
  exact Fintype.sum_empty _

theorem present_sum {α G : Type*} [AddCommMonoid G] {o : Option α} {x : α}
    (ho : o = some x) (F : Given o → G) : ∑ i, F i = F ⟨x,ho⟩ :=
  Fintype.sum_subsingleton F _

variable {R : Region} (c : Restrictions R)

abbrev Opt := Given c.optical
abbrev Low := Given c.lower
abbrev Index := Fin 3 ⊕ (c.Opt ⊕ c.Low)

def graph : c.Index := Sum.inl 0
def top : c.Index := Sum.inl 1
def side : c.Index := Sum.inl 2
def light (o : c.Opt) : c.Index := Sum.inr (Sum.inl o)
def bottom (s : c.Low) : c.Index := Sum.inr (Sum.inr s)

def code : c.Index → Fin 5
  | .inl i => i.castAdd 2
  | .inr (.inl _) => 3
  | .inr (.inr _) => 4

theorem code_injective : Function.Injective c.code := by
  rintro (i | o | s) (k | v | t) h <;> simp only [code] at h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun x : Fin 5 => x.val) h))
  · fin_cases i <;> contradiction
  · fin_cases i <;> contradiction
  · fin_cases k <;> contradiction
  · rw [Subsingleton.elim o v]
  · contradiction
  · fin_cases k <;> contradiction
  · contradiction
  · rw [Subsingleton.elim s t]

theorem cases {P : c.Index → Prop} (hg : P c.graph) (ht : P c.top) (hs : P c.side)
    (ho : ∀ o, P (c.light o)) (hl : ∀ s, P (c.bottom s)) (i : c.Index) : P i := by
  rcases i with i | o | s
  · fin_cases i
    · exact hg
    · exact ht
    · exact hs
  · exact ho o
  · exact hl s

def selected : Set c.Index := {i | i = c.top ∨ ∃ o, i = c.light o}

theorem mem_selected (i : c.Index) :
    i ∈ c.selected ↔ i = c.top ∨ ∃ o, i = c.light o := Iff.rfl

theorem sum_indices {G : Type*} [AddCommMonoid G] (F : c.Index → G) :
    ∑ i, F i = (F c.graph + F c.top + F c.side) +
      ((∑ o, F (c.light o)) + ∑ s, F (c.bottom s)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three]
  rfl

def f : c.Index → ChartPoint → ℝ
  | .inl i => ![fun p => p.1 - R.height p.2, fun p => c.ell - p.1, R.sideFunction] i
  | .inr (.inl o) => fun p => o.val.1.u p - o.val.2
  | .inr (.inr s) => fun p => p.1 - s.val

def D : Set ChartPoint := {p ∈ R.omega | p.1 ≤ c.ell ∧
  (∀ o : c.Opt, o.val.2 ≤ o.val.1.u p) ∧ (∀ s : c.Low, s.val ≤ p.1)}

theorem subset : c.D ⊆ R.omega := fun _ h => h.1
theorem subset_O : c.D ⊆ R.O := c.subset.trans R.toShape.omega_subset

theorem mem_iff (p : ChartPoint) : p ∈ c.D ↔ p ∈ R.O ∧ ∀ i, 0 ≤ c.f i p := by
  constructor
  · intro h
    refine ⟨c.subset_O h,c.cases ?_ ?_ ?_ (fun o => ?_) (fun s => ?_)⟩
    · exact sub_nonneg.mpr h.1.2.1
    · exact sub_nonneg.mpr h.2.1
    · exact R.toShape.side_nonneg h.1
    · exact sub_nonneg.mpr (h.2.2.1 o)
    · exact sub_nonneg.mpr (h.2.2.2 s)
  · rintro ⟨hp,h⟩
    have hu : p.1 ≤ c.ell := sub_nonneg.mp (h c.top)
    have hv : 0 ≤ R.radius - ‖p.2‖ - R.speed * p.1 := h c.side
    exact ⟨⟨hp,sub_nonneg.mp (h c.graph),hu.trans c.le_final,by linarith⟩,
      hu,fun o => sub_nonneg.mp (h (c.light o)),fun s => sub_nonneg.mp (h (c.bottom s))⟩

theorem continuous_f (i : c.Index) : ContinuousOn (c.f i) R.O := by
  refine c.cases (P := fun i => ContinuousOn (c.f i) R.O) ?_ ?_ ?_ (fun o => ?_) (fun s => ?_) i
  · exact continuous_fst.continuousOn.sub (R.height_smooth.continuousOn.comp
      continuous_snd.continuousOn fun p hp => ⟨p,hp,rfl⟩)
  · exact continuousOn_const.sub continuous_fst.continuousOn
  · exact (continuousOn_const.sub continuous_snd.continuousOn.norm).sub
      (continuousOn_const.mul continuous_fst.continuousOn)
  · exact o.val.1.smoothu.smoothOn.continuousOn.sub continuousOn_const
  · exact continuous_fst.continuousOn.sub continuousOn_const

theorem compact : IsCompact c.D := by
  have he : c.D = ⋂ i : c.Index, {p ∈ R.omega | 0 ≤ c.f i p} := by
    ext p
    rw [mem_iInter]
    exact ⟨fun h i => ⟨h.1, ((c.mem_iff p).mp h).2 i⟩,
      fun h => (c.mem_iff p).mpr ⟨(h c.top).1.1,fun i => (h i).2⟩⟩
  apply R.compact.of_isClosed_subset _ c.subset
  rw [he]
  exact isClosed_iInter fun i => R.compact.isClosed.isClosed_le continuousOn_const
    ((c.continuous_f i).mono R.toShape.omega_subset)

end Restrictions
end Curvature.Bel
