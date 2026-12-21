import Curvature.Parabolic.Composition.Bounds

/-!
# Mixed seminorms for substitution

Definition 20.7(iii). Sum once over each pair of multi-indices
and take the supremum of the full vector length. The sum is
extended-valued on noncompact domains. On the substitution class
all ordered words are bounded by the same sum.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ContDiff SchwartzMap
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (Domain axis directional coordinateDirections MultiIndex)

open Sobolev (indices mem_indices multiplicity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def axes {l : ℕ} (a : MultiIndex 2) (b : MultiIndex l) : List (X × Domain l) :=
  (coordinateDirections a).map (fun v => (v,0)) ++
    (coordinateDirections b).map (fun v => (0,v))

def Γ {l : ℕ} (G : X × Domain l → E) (n : ℕ) (ρ : ℝ) : ℝ≥0∞ :=
  ∑ a ∈ indices 2 n, ∑ b ∈ indices l (n - ∑ i, a i),
    ⨆ y : X, ⨆ z : Domain l, ⨆ _ : ‖z‖ ≤ ρ, ‖directional (axes a b) G (y,z)‖ₑ

theorem axes_length {l : ℕ} (a : MultiIndex 2) (b : MultiIndex l) :
    (axes a b).length = (∑ i, a i) + ∑ j, b j := by simp [axes]

private theorem split (l : List Slot) :
    ∃ (a : List (Fin 2)) (b : List (Fin 3)), (l.map dir).Perm
      ((a.map fun j => (axis j,(0:Z))) ++ (b.map fun j => ((0:X),axis j))) := by
  induction l with
  | nil => exact ⟨[],[],.nil⟩
  | cons i l ih =>
    obtain ⟨a,b,h⟩ := ih
    cases i with
    | inl i => exact ⟨i::a,b,h.cons _⟩
    | inr i =>
      refine ⟨a,i::b,(h.cons _).trans ?_⟩
      exact (List.perm_middle).symm

theorem sorted (l : List Slot) :
    ∃ (a : MultiIndex 2) (b : MultiIndex 3), (l.map dir).Perm (axes a b) := by
  obtain ⟨a,b,h⟩ := split l
  have ha := (Sobolev.coordinateDirections_perm a).map (fun v => (v,(0:Z)))
  have hb := (Sobolev.coordinateDirections_perm b).map (fun v => ((0:X),v))
  refine ⟨multiplicity a,multiplicity b,h.trans ?_⟩
  simpa only [axes,List.map_map,Function.comp_def] using ha.append hb

variable {G : X × Z → E} {y₀ y₁ : X} {r ρ A : ℝ} {m n : ℕ}

theorem ordered_le (hG : ContDiff ℝ ∞ G) (l : List Slot) (hl : l.length ≤ n)
    (y : X) (z : Z) (hz : ‖z‖ ≤ ρ) :
    ‖directional (l.map dir) G (y,z)‖ₑ ≤ Γ G n ρ := by
  obtain ⟨a,b,h⟩ := sorted l
  have ht := h.length_eq
  rw [axes_length,List.length_map] at ht
  have ha : a ∈ indices 2 n := mem_indices.mpr (by omega)
  have hb : b ∈ indices 3 (n-∑ i, a i) := mem_indices.mpr (by omega)
  have hc : ContDiffOn ℝ n G univ := (hG.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffOn
  rw [Sobolev.directional_perm isOpen_univ hc (by simpa using hl) h (mem_univ (y,z))]
  unfold Γ
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) ha)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hb)
  exact le_iSup_of_le y (le_iSup₂_of_le z hz le_rfl)

theorem bound_of_gamma (hG : ContDiff ℝ ∞ G) (hh : Γ G n ρ ≤ ENNReal.ofReal A) (ha : 0 ≤ A) :
    Bound G n ρ A :=
  fun l hl y z hz => (ENNReal.ofReal_le_ofReal_iff ha).mp
    ((ofReal_norm _).trans_le ((ordered_le hG l hl y z hz).trans hh))

end Curvature.Parabolic.Composition
