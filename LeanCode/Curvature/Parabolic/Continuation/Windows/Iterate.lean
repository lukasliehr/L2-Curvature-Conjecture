import Curvature.Parabolic.Continuation.Windows.Grid
import Curvature.Parabolic.Continuation.Windows.Basic

/-!
# Finitely many smooth restarts

For `st:fd023-1:restart-windows` each new centre is inside the
previous interval and strictly before the original endpoint.
Evaluation gives smooth traces in all orders. We shrink once at
each step and restrict all the previous families to the new set.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Sobolev (Domain)
variable {d : ℕ} {p : Parameters d} {l : p.Λ}

namespace Setup
variable (A : Setup p l)

def CanRestart : Prop :=
  ∀ c ∈ p.interval, ∀ U : Set (Domain d), IsOpen U → U ⊆ A.neighbourhood →
    Smooth p c U → (∀ z ∈ U, ‖trace p c 6 z‖ ≤ budget p l) → Nonempty (Window p U c A.pos)

theorem iterate (hr : A.CanRestart) (n : ℕ) (hn : left p.a A.T n < p.b) :
    ∃ U, IsOpen U ∧ l.val ∈ U ∧ U ⊆ A.neighbourhood ∧
      ∀ i ≤ n, Nonempty (Window p U (left p.a A.T i) A.pos) := by
  induction n with
  | zero =>
    have ha := left_mem_Icc.mpr p.span.le
    have hu := smooth_start p A.subset
    obtain ⟨U,ho,hl,hs,hb⟩ := shrink p l ha A.isOpen A.centre hu
    refine ⟨U,ho,hl,hs,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi,left_zero]
    exact hr _ ha U ho hs (fun j => (hu j).mono hs) hb
  | succ n ih =>
    obtain ⟨V,hV,hl,hv,hW⟩ := ih ((left_strict _ A.pos (Nat.lt_succ_self n)).trans hn)
    obtain ⟨W⟩ := hW n le_rfl
    have hc : left p.a A.T (n+1) ∈ p.interval := ⟨le_left _ A.pos _,hn.le⟩
    have he : left p.a A.T (n+1) ∈ Icc (left p.a A.T n) (left p.a A.T n + A.T) := by
      rw [left_succ]
      have ht := A.pos
      exact ⟨by linarith,by linarith⟩
    have hu := W.smooth_trace he hc
    obtain ⟨U,ho,hl',hs,hb⟩ := shrink p l hc hV hl hu
    refine ⟨U,ho,hl',hs.trans hv,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl|hi'
    · exact hr _ hc U ho (hs.trans hv) (fun j => (hu j).mono hs) hb
    · exact (hW i (Nat.le_of_lt_succ hi')).map fun Z => Z.narrow ho hs

end Setup

structure Cover (p : Parameters d) (l : p.Λ) where
  A : Setup p l
  U : Set (Domain d)
  isOpen : IsOpen U
  centre : l.val ∈ U
  smaller : U ⊆ A.neighbourhood
  n : ℕ
  last : Last p.a p.b A.T n
  window : ∀ i ≤ n, Window p U (left p.a A.T i) A.pos

theorem Setup.cover (A : Setup p l) (hr : A.CanRestart) : Nonempty (Cover p l) := by
  obtain ⟨n,hn⟩ := exists_last p.span A.pos
  obtain ⟨U,ho,hl,hs,hw⟩ := A.iterate hr n hn.before
  exact ⟨⟨A,U,ho,hl,hs,n,hn,fun i hi => (hw i hi).some⟩⟩

namespace Cover
variable (C : Cover p l)

abbrev T := C.A.T
abbrev b (i : ℕ) := left p.a C.T i

theorem subset : C.U ⊆ p.Λ := C.smaller.trans C.A.subset

theorem duration : C.T = Graph.Reduction.time (budget p l) p.R C.A.M := rfl

theorem positive : 0 < C.T := C.A.pos

theorem indices {i : ℕ} : i ≤ C.n ↔ C.b i < p.b := C.last.indices

theorem reaches : p.b + C.T/2 ≤ C.b C.n + C.T := C.last.margin

theorem cover {s : ℝ} (hs : s ∈ p.interval) :
    ∃ i ≤ C.n, s ∈ Icc (C.b i) (C.b i + C.T/2) ∧ (s = p.a ∨ C.b i < s) :=
  C.last.cover hs

theorem cover_extended {s : ℝ} (hs : s ∈ Ico p.a (p.b + C.T/2)) :
    ∃ i ≤ C.n, (s = p.a ∧ i = 0 ∨ C.b i < s) ∧ s < C.b i + C.T := by
  have ht := C.positive
  by_cases ha : s = p.a
  · exact ⟨0,Nat.zero_le _,.inl ⟨ha,rfl⟩,by rw [ha,b,left_zero]; linarith⟩
  rcases le_or_gt s p.b with hb|hb
  · obtain ⟨i,hi,hu,hl⟩ := C.cover ⟨hs.1,hb⟩
    exact ⟨i,hi,.inr (hl.resolve_left ha),hu.2.trans_lt (by linarith)⟩
  · exact ⟨C.n,le_rfl,.inr (C.last.before.trans hb),hs.2.trans_le C.reaches⟩

end Cover
end Curvature.Parabolic.Continuation.Windows
