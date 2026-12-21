import Curvature.Einstein.State.Commutator.Estimate
import Curvature.Einstein.State.Commuted

/-!
# Within-time differentiation of expressions in a spatial slice

In `st:a15-wave:iteration`, a time derivative raises the sum of spatial
orders by at most one, preserves the lower bound on the number of
factors, and introduces at most one new factor. The bounds hold for
every solution in the same coefficient region.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.MixedBounds

open Reduction (E State)
open Commutator (Slice Bound)

variable {K L : Region} {T t : ℝ} {G : Field E} {U : Field State}
local notation "I" => Icc (-T) T

/-- A total representative of the solution's spatial slices. Only its
values on the given interval are ever differentiated. -/
def sample (h : SmoothPath K L T G U) (t : ℝ) : Slice L := by
  classical
  let s : I := if ht : t ∈ I then ⟨t,ht⟩ else ⟨0,h.toStatePath.zero_mem⟩
  exact ⟨G s.val,U s.val,U s.val,h.values _ s.property,h.toStatePath.smooth_space s.property,
    h.smooth.smooth s.property,h.smooth.smooth s.property,
    fun x => (h.gradient s.val s.property x).2⟩

theorem sample_G (h : SmoothPath K L T G U) (ht : t ∈ I) : (sample h t).G = G t := by
  simp only [sample,dif_pos ht]

theorem sample_V (h : SmoothPath K L T G U) (ht : t ∈ I) : (sample h t).V = U t := by
  simp only [sample,dif_pos ht]

theorem sample_Y (h : SmoothPath K L T G U) (ht : t ∈ I) : (sample h t).Y = U t := by
  simp only [sample,dif_pos ht]

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def Derivative (u v : Slice L → Domain → V) : Prop :=
  ∀ {K : Region} {T : ℝ} {G : Field E} {U : Field State},
    ∀ h : SmoothPath K L T G U, Solves T G U U → ∀ t ∈ Icc (-T) T, ∀ x,
      HasDerivWithinAt (fun s => u (sample h s) x) (v (sample h t) x) (Icc (-T) T) t

/-- An expression with k derivatives, total spatial order at most d,
and between n and m state factors. Its derivative has the same
property at the next order. -/
def Chain (k d n m : ℕ) (u : Slice L → Domain → V) : Prop :=
  match k with
  | 0 => Bound d 0 n m u
  | j+1 => Bound d 0 n m u ∧ ∃ v, Derivative u v ∧ Chain j (d+1) n (m+1) v

namespace Chain

variable {k d d' n n' m m' : ℕ} {u v : Slice L → Domain → V}

theorem bound (hu : Chain k d n m u) : Bound d 0 n m u := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1

theorem congr (hu : Chain k d n m u) (he : ∀ Z x, v Z x = u Z x) : Chain k d n m v :=
  (show v = u from funext fun Z => funext (he Z)).symm ▸ hu

theorem mono (hu : Chain k d n m u) (hd : d ≤ d') (hn : n' ≤ n) (hm : m ≤ m') :
    Chain k d' n' m' u := by
  induction k generalizing d d' m m' u with
  | zero => exact hu.bound.mono hd le_rfl hn hm
  | succ k ih =>
    obtain ⟨hb,w,hw,hc⟩ := hu
    exact ⟨hb.mono hd le_rfl hn hm,w,hw,ih hc (by omega) (by omega)⟩

theorem lower (hu : Chain (k+1) d n m u) : Chain k d n m u := by
  induction k generalizing d m u with
  | zero => exact hu.bound
  | succ k ih =>
    obtain ⟨hb,w,hw,hc⟩ := hu
    exact ⟨hb,w,hw,ih hc⟩

theorem add (hu : Chain k d n m u) (hv : Chain k d n m v) : Chain k d n m (u+v) := by
  induction k generalizing d m u v with
  | zero => exact hu.bound.add hv.bound
  | succ k ih =>
    obtain ⟨hb,w,hw,hc⟩ := hu
    obtain ⟨hb',w',hw',hc'⟩ := hv
    refine ⟨hb.add hb',w+w',?_,ih hc hc'⟩
    exact fun h he t ht x => (hw h he t ht x).add (hw' h he t ht x)

theorem sub (hu : Chain k d n m u) (hv : Chain k d n m v) : Chain k d n m (u-v) := by
  induction k generalizing d m u v with
  | zero => exact hu.bound.sub hv.bound
  | succ k ih =>
    obtain ⟨hb,w,hw,hc⟩ := hu
    obtain ⟨hb',w',hw',hc'⟩ := hv
    refine ⟨hb.sub hb',w-w',?_,ih hc hc'⟩
    exact fun h he t ht x => (hw h he t ht x).sub (hw' h he t ht x)

theorem linear (hu : Chain k d n m u) (A : V →L[ℝ] W) :
    Chain k d n m (fun Z x => A (u Z x)) := by
  induction k generalizing d m u with
  | zero => exact hu.bound.linear A
  | succ k ih =>
    obtain ⟨hb,w,hw,hc⟩ := hu
    refine ⟨hb.linear A,_,?_,ih hc⟩
    exact fun h he t ht x => A.hasFDerivAt.comp_hasDerivWithinAt t (hw h he t ht x)

theorem nsmul (hu : Chain k d n m u) (a : ℕ) :
    Chain k d n m (fun Z x => a • u Z x) := by
  apply (hu.linear ((a:ℝ) • ContinuousLinearMap.id ℝ V)).congr
  intro Z x
  simp [Nat.cast_smul_eq_nsmul]

theorem zero : Chain (L := L) k d n m (0 : Slice L → Domain → V) := by
  induction k generalizing d m with
  | zero => exact Bound.zero
  | succ k ih =>
    refine ⟨Bound.zero,0,?_,ih⟩
    exact fun _ _ _ _ _ => (hasDerivAt_const _ _).hasDerivWithinAt

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Slice L → Domain → V)
    (hf : ∀ i ∈ s, Chain k d n m (f i)) :
    Chain k d n m (fun Z x => ∑ i ∈ s, f i Z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    have hh := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact ((hf i (Finset.mem_insert_self _ _)).add hh).congr fun _ _ => Finset.sum_insert hi

theorem apply {A : Slice L → Domain → V →L[ℝ] W}
    (hA : Chain k d n m A) (hu : Chain k d' n' m' u) :
    Chain k (d+d') (n+n') (m+m') (fun Z x => A Z x (u Z x)) := by
  induction k generalizing d d' m m' A u with
  | zero => exact hA.bound.apply hu.bound
  | succ k ih =>
    have h₁ := hA.lower
    have h₂ := hu.lower
    obtain ⟨ha,B,hb,hc⟩ := hA
    obtain ⟨hf,w,hw,hg⟩ := hu
    let v := fun (Z : Slice L) (x : Domain) => B Z x (u Z x) + A Z x (w Z x)
    refine ⟨ha.apply hf,v,?_,?_⟩
    · exact fun h he t ht x => (hb h he t ht x).clm_apply (hw h he t ht x)
    · have hp := (ih hc h₂).mono (d' := d+d'+1) (m' := m+m'+1) (by omega) le_rfl (by omega)
      exact hp.add ((ih h₁ hg).mono (by omega) le_rfl (by omega))

theorem terminal (hu : Chain k d n m u) :
    ∃ v, Bound (d+k) 0 n (m+k) v ∧
      ∀ {K : Region} {T : ℝ} {G : Field E} {U : Field State},
        ∀ h : SmoothPath K L T G U, Solves T G U U → ∀ t ∈ Icc (-T) T, ∀ x,
          iteratedDerivWithin k (fun s => u (sample h s) x) (Icc (-T) T) t =
            v (sample h t) x := by
  induction k generalizing d m u with
  | zero =>
    exact ⟨u,hu.bound,fun _ _ _ _ _ => by rw [iteratedDerivWithin_zero]⟩
  | succ k ih =>
    obtain ⟨_,w,hw,hc⟩ := hu
    obtain ⟨v,hb,hv⟩ := ih hc
    refine ⟨v,by simpa only [add_assoc,add_comm 1 k] using hb,?_⟩
    intro K T G U h he t ht x
    have hi := uniqueDiffOn_Icc (show -T < T by linarith [h.time])
    have hd : EqOn (derivWithin (fun s => u (sample h s) x) (Icc (-T) T))
        (fun s => w (sample h s) x) (Icc (-T) T) :=
      fun s hs => (hw h he s hs x).derivWithin (hi _ hs)
    rw [iteratedDerivWithin_succ',(iteratedDerivWithin_congr hd) ht]
    exact hv h he t ht x

end Chain
end Curvature.Einstein.Iteration.MixedBounds
