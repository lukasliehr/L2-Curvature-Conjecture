import Curvature.Parabolic.Interior.Mixed.Test

/-!
# Uniform induction on space and time

For `st:fd023-1:local-mixed`, in the spatial induction choose an
intermediate radius before applying the previous estimate. At each
time step the radius is unchanged. Removing one time letter pays
for both possible new spatial letters and preserves the weighted
order of the remaining word.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior.Mixed
variable {r R M B C : ℝ} {m n : ℕ}

theorem clocks_le (l : Word) : clocks l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => cases i <;> simp only [clocks_cons,clocks_time,List.length_cons] <;> omega

theorem order_length (l : Word) : order l ≤ 2*l.length := by
  unfold order
  have := clocks_le l
  omega

theorem child_order {l k w : Word} (hl : order l ≤ n)
    (ht : clocks l = clocks k + 1) (hs : l.length = k.length + 1)
    (hw : w.length ≤ k.length + 2) (hw' : clocks w ≤ clocks k) :
    order w ≤ n ∧ clocks w < clocks l := by
  unfold order at *
  omega

namespace Problem
variable (p : Problem R M B n)

def Bounded (r : ℝ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ x ∈ Q p.z r, ∀ l : Word, order l ≤ n → clocks l ≤ m → |jet l p.u x| ≤ C * p.η

theorem base (hr : 0 < r) (hrR : r ≤ R) : p.Spatial r 0 (max 1 M) := by
  intro x hx l hl
  have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  subst l
  exact (p.value x (Interior.subset _ hr.le hrR hx)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) p.pos.le)

theorem advance {s K : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hrs : r ≤ s)
    (hs : p.Spatial s m C) (h : ∀ x ∈ Q p.z r, ‖D (p.array m) x‖ ≤ K * p.η) :
    p.Spatial r (m+1) (max C K) := by
  intro x hx l hl
  rcases Nat.eq_or_lt_of_le hl with he|he
  · have ho := p.inside (Interior.subset p.z hr.le hrR hx)
    exact (p.entry_one ho l he).trans ((h x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) p.pos.le))
  · exact hs.mono hr.le hrs (le_max_left _ _) x hx l (by omega)

theorem initial_time (h : p.Spatial r n C) : p.Bounded r 0 C := by
  intro x hx l hl ht
  obtain ⟨k,rfl⟩ := spatial_iff l (Nat.eq_zero_of_le_zero ht)
  exact h x hx k (by simpa [order] using hl)

theorem next_time (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ B)
    (hc : 1 ≤ C) (h : p.Bounded r m C) : p.Bounded r (m+1) (max C (cost n B*C)) := by
  intro x hx l hl ht
  rcases le_or_gt (clocks l) m with hsmall|hpos
  · exact (h _ hx l hl hsmall).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) p.pos.le)
  obtain ⟨k,hp,hk,hlk⟩ := time_iff (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hpos))
  have hi := Interior.subset p.z hr.le hrR hx
  have hh : p.Known x k 2 (C * p.η) := by
    intro w hw hw'
    obtain ⟨ha,hb⟩ := child_order hl hk hlk hw hw'
    exact h x hx w ha (by omega)
  rw [perm p.opened p.state hp (p.inside hi)]
  have he := p.temporal hb (by unfold order at hl; omega : k.length ≤ n) hi
    (le_mul_of_one_le_left p.pos.le hc) hh
  rw [← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) p.pos.le)

end Problem

theorem time_induction (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ B) (hc : 1 ≤ C)
    (hs : ∀ p : Problem R M B n, p.Spatial r n C) (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Problem R M B n, p.Bounded r m K := by
  induction m with
  | zero => exact ⟨C,hc,fun p => p.initial_time (hs p)⟩
  | succ m ih =>
    obtain ⟨K,hK,h⟩ := ih
    exact ⟨max K (cost n B*K),hK.trans (le_max_left _ _),
      fun p => p.next_time hr hrR hb hK (h p)⟩

/-- Only the linear, zero-drift instance of the cylinder estimate is used. -/
theorem space_induction (hb : 0 ≤ B) (hr : 0 < r) (hrR : r < R) (hm : m ≤ n)
    (step : ∀ j : ℕ, ∀ a b K : ℝ, 0 < a → a < b → 1 ≤ K →
      ∃ D : ℝ, ∀ p : Problem R M B n, Test p.z b K p.η 0 (p.array j) p.A 0 →
        ∀ x ∈ Q p.z a, ‖Interior.D (p.array j) x‖ ≤ D * p.η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Problem R M B n, p.Spatial r m C := by
  induction m generalizing r with
  | zero => exact ⟨max 1 M,le_max_left _ _,fun p => p.base hr hrR.le⟩
  | succ m ih =>
    let s := (r+R)/2
    have hrs : r < s := by unfold s; linarith
    have hsR : s < R := by unfold s; linarith
    obtain ⟨C,hc,h⟩ := ih (hr.trans hrs) hsR (by omega)
    obtain ⟨K,hk⟩ := step m r s (bufferCost m n B C) hr hrs (le_max_left _ _)
    refine ⟨max C K,hc.trans (le_max_left _ _),fun p => ?_⟩
    exact p.advance hr hrR.le hrs.le (h p)
      (hk p (p.test (hr.trans hrs) hsR.le hb hc hm (h p)))

end Curvature.Parabolic.Interior.Mixed
