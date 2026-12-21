import Curvature.Graph.TensorJets

/-!
# One integrable factor in each curvature contraction

For `st:a15-induced:persistence`, a zero-degree coefficient is
only bounded. Each positive-degree expression has, in addition,
a bound containing one factor of the jet envelope. The second
bound is preserved by the same contractions as the first one.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Graph.Intrinsic
open TensorJets (Family Formula Field jet inverse)

structure Test (b d : ℝ) (n : ℕ) (g : Field) (x : TensorJets.X) : Prop where
  nonneg : 0 ≤ d
  le : d ≤ b
  value : ‖g x‖ ≤ b
  inv : ‖inverse g x‖ ≤ b
  derivative : ∀ l : List (Fin 4), 0 < l.length → l.length ≤ n → ‖jet l g x‖ ≤ d

variable {b d : ℝ} {n m : ℕ} {g : Field} {x : TensorJets.X}

theorem Test.mono (h : Test b d n g x) (hm : m ≤ n) : Test b d m g x :=
  ⟨h.nonneg,h.le,h.value,h.inv,fun l hl hu => h.derivative l hl (hu.trans hm)⟩

theorem contraction {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Family V} (hf : Formula n F) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g U}, Chart.IsMetricOn g U → ∀ {x}, x ∈ U →
      ∀ {d : ℝ}, Test b d n g x → ‖F g x‖ ≤ C ∧ (0 < n → ‖F g x‖ ≤ C * d) := by
  induction hf with
  | coord l =>
    refine ⟨max 1 b,zero_le_one.trans (le_max_left _ _),fun {_ _} _ {_} _ {_} h => ?_⟩
    cases l with
    | nil => exact ⟨h.value.trans (le_max_right _ _),by simp⟩
    | cons i l =>
      have he := h.derivative (i::l) (by simp) le_rfl
      exact ⟨he.trans (h.le.trans (le_max_right _ _)),fun _ =>
        he.trans (le_mul_of_one_le_left h.nonneg (le_max_left _ _))⟩
  | inv =>
    exact ⟨max 0 b,le_max_left _ _,fun {_ _} _ {_} _ {_} h =>
      ⟨h.inv.trans (le_max_right _ _),fun h => False.elim (Nat.lt_irrefl _ h)⟩⟩
  | zero n => exact ⟨0,le_rfl,by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨C,hC,hc⟩ := h₁
    obtain ⟨D,hD,hd⟩ := h₂
    refine ⟨C+D,add_nonneg hC hD,fun {_ _} hg {_} hx {_} h => ?_⟩
    obtain ⟨u,v⟩ := hc hg hx h
    obtain ⟨w,z⟩ := hd hg hx h
    exact ⟨(norm_add_le _ _).trans (add_le_add u w),fun hn =>
      (norm_add_le _ _).trans ((add_le_add (v hn) (z hn)).trans_eq (add_mul _ _ _).symm)⟩
  | map _ L ih =>
    obtain ⟨C,hC,hc⟩ := ih
    refine ⟨‖L‖*C,by positivity,fun {_ _} hg {_} hx {_} h => ?_⟩
    obtain ⟨u,v⟩ := hc hg hx h
    exact ⟨(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left u (norm_nonneg _)),
      fun hn => (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (v hn)
        (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩
  | @bilinear V W Y _ _ _ _ _ _ n m F H _ _ L h₁ h₂ =>
    obtain ⟨C,hC,hc⟩ := h₁
    obtain ⟨D,hD,hd⟩ := h₂
    refine ⟨‖L‖*C*D,by positivity,fun {g _} hg {x} hx {d} h => ?_⟩
    obtain ⟨u,v⟩ := hc hg hx (h.mono (Nat.le_add_right n m))
    obtain ⟨w,z⟩ := hd hg hx (h.mono (Nat.le_add_left m n))
    have hh {r s : ℝ} (hr : ‖F g x‖ ≤ r) (hs : ‖H g x‖ ≤ s) :
        ‖L (F g x) (H g x)‖ ≤ ‖L‖ * r * s :=
      L.le_of_opNorm₂_le_of_le le_rfl hr hs
    refine ⟨hh u w,fun hn => ?_⟩
    by_cases hn' : 0 < n
    · exact (hh (v hn') w).trans_eq (by ring)
    exact (hh u (z (by omega))).trans_eq (by ring)
  | congr _ he ih =>
    obtain ⟨C,hC,hc⟩ := ih
    refine ⟨C,hC,fun {_ _} hg {_} hx {_} h => ?_⟩
    rw [he hg _ hx]
    exact hc hg hx h

theorem jet_factor (j : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g U}, Chart.IsMetricOn g U → ∀ {x}, x ∈ U →
      ∀ {d : ℝ}, Test b d (2+j) g x → ‖Chart.curvatureJet g j x‖ ≤ C * d := by
  obtain ⟨C,hC,h⟩ := contraction (TensorJets.curvatureJet j) b
  exact ⟨C,hC,fun {_ _} hg {_} hx {_} hh => (h hg hx hh).2 (by omega)⟩

end Curvature.Graph.Intrinsic
