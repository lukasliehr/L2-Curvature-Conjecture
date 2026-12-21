import Curvature.Parabolic.Continuation.Windows.Iterate
import Curvature.Parabolic.Continuation.Windows.Agreement
import Curvature.Parabolic.Continuation.Windows.Jets

/-!
# All overlaps of the half-step grid

For `st:fd023-1:restart-windows` consecutive windows meet on a
positive-length interval. At a one-point overlap the intervening
window identifies both full jets at that point.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Sobolev (Domain Hs)
variable {d : ℕ} {p : Parameters d} {l : p.Λ} {c b T s : ℝ} {ht : 0 < T}
    {U : Set (Domain d)}

theorem Window.positive_overlap (W : Window p U c ht) (Z : Window p U b ht)
    (hcb : c ≤ b) (hpos : b < c+T)
    (hw : s ∈ Icc c (c+T)) (hz : s ∈ Icc b (b+T)) :
    SameJet W.family Z.family s := by
  have hf : Icc b (c+T) ⊆ Icc c (c+T) := Icc_subset_Icc hcb le_rfl
  have hg : Icc b (c+T) ⊆ Icc b (b+T) := Icc_subset_Icc_right (add_le_add_left hcb _)
  exact same_jet hpos hf hg
    (fun z h => W.overlap Z hcb h.1 (hf h.2.1) (hg h.2.1) z.2.2) ⟨hz.1,hw.2⟩

namespace Cover
variable (C : Cover p l) {i j : ℕ}

theorem successive (i : ℕ) : C.b (i+1) = C.b i + C.T/2 :=
  left_succ _ _ _

theorem consecutive (i : ℕ) :
    Icc (C.b i) (C.b i + C.T) ∩ Icc (C.b (i+1)) (C.b (i+1) + C.T) =
      Icc (C.b (i+1)) (C.b (i+1) + C.T/2) := C.last.overlap i

theorem ordered (hi : i ≤ C.n) (hj : j ≤ C.n) (hij : i ≤ j)
    (hw : s ∈ Icc (C.b i) (C.b i+C.T)) (hz : s ∈ Icc (C.b j) (C.b j+C.T)) :
    SameJet (C.window i hi).family (C.window j hj).family s := by
  have ht := C.positive
  have hm : StrictMono C.b := left_strict _ ht
  rcases (hz.1.trans hw.2).eq_or_lt with he|he
  · have hj' : j = i+2 := hm.injective (he.trans (left_two _ _ _).symm)
    have hn : i+1 ≤ C.n := by omega
    have hs : s = C.b i+C.T := le_antisymm hw.2 (he.ge.trans hz.1)
    have h₁ := C.successive i
    have h₂ : C.b j = C.b (i+1) + C.T/2 := by rw [hj']; exact C.successive _
    have hu : s ∈ Icc (C.b (i+1)) (C.b (i+1)+C.T) := ⟨by linarith,by linarith⟩
    exact ((C.window i hi).positive_overlap (C.window (i+1) hn)
      (hm.monotone (Nat.le_succ i)) (by change C.b (i+1) < C.b i+C.T; linarith)
      hw hu).trans ((C.window (i+1) hn).positive_overlap (C.window j hj)
        (hm.monotone (by omega)) (by change C.b j < C.b (i+1)+C.T; linarith) hu hz)
  · exact (C.window i hi).positive_overlap (C.window j hj) (hm.monotone hij) he hw hz

theorem agreement (hi : i ≤ C.n) (hj : j ≤ C.n)
    (hw : s ∈ Icc (C.b i) (C.b i+C.T)) (hz : s ∈ Icc (C.b j) (C.b j+C.T)) :
    SameJet (C.window i hi).family (C.window j hj).family s := by
  rcases le_total i j with hij|hji
  · exact C.ordered hi hj hij hw hz
  · exact (C.ordered hj hi hji hz hw).symm

end Cover
end Curvature.Parabolic.Continuation.Windows
