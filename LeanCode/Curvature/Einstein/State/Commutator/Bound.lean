import Curvature.Einstein.State.Commutator.Envelope

/-!
# Pointwise estimates stable under operator evaluation

The constants of each estimate are fixed before choosing the slice.
Bounds compose by addition, finite summation, and application of a
linear map or of a varying operator. This keeps track of the single
possible Y factor at the lowest order.

See `st:fd029-1:normalized-energy`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.Commutator
open Sobolev (axis MultiIndex)
open Weighted (degree)
open Reduction (E State)

variable {L : Region} {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

def Bound (d y n m : ℕ) (u : Slice L → Domain → V) : Prop :=
  ∃ e, Envelope L d y n m e ∧ ∀ Z x, ‖u Z x‖ ≤ e Z x

namespace Bound
variable {d y n m d' y' n' m' : ℕ} {u v : Slice L → Domain → V}

theorem mono (hu : Bound d y n m u) (hd : d ≤ d') (hy : y ≤ y') (hn : n' ≤ n) (hm : m ≤ m') :
    Bound d' y' n' m' u := by
  obtain ⟨e,he,h⟩ := hu
  exact ⟨e,he.mono hd hy hn hm,h⟩

theorem congr (hu : Bound d y n m u) (he : ∀ Z x, v Z x = u Z x) : Bound d y n m v :=
  (show v = u from funext fun Z => funext (he Z)).symm ▸ hu

theorem zero : Bound (L := L) d y n m (0 : Slice L → Domain → V) :=
  ⟨0,.zero,fun _ _ => (norm_zero).le⟩

theorem add (hu : Bound d y n m u) (hv : Bound d y n m v) : Bound d y n m (u+v) := by
  obtain ⟨e,he,h⟩ := hu
  obtain ⟨f,hf,k⟩ := hv
  exact ⟨_,he.add hf,fun Z x => (norm_add_le _ _).trans (add_le_add (h Z x) (k Z x))⟩

theorem sub (hu : Bound d y n m u) (hv : Bound d y n m v) : Bound d y n m (u-v) := by
  obtain ⟨e,he,h⟩ := hu
  obtain ⟨f,hf,k⟩ := hv
  exact ⟨_,he.add hf,fun Z x => (norm_sub_le _ _).trans (add_le_add (h Z x) (k Z x))⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Slice L → Domain → V)
    (hf : ∀ i ∈ s, Bound d y n m (f i)) :
    Bound d y n m (fun Z x => ∑ i ∈ s, f i Z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    have h := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact ((hf i (Finset.mem_insert_self _ _)).add h).congr fun _ _ => Finset.sum_insert hi

theorem nsmul (hu : Bound d y n m u) (k : ℕ) :
    Bound d y n m (fun Z x => k • u Z x) := by
  obtain ⟨e,he,h⟩ := hu
  exact ⟨_,he.scale (Nat.cast_nonneg k),fun Z x =>
    norm_nsmul_le.trans (mul_le_mul_of_nonneg_left (h Z x) (Nat.cast_nonneg k))⟩

theorem bounded {C : ℝ} (hc : 0 ≤ C) (h : ∀ Z x, ‖u Z x‖ ≤ C) : Bound 0 0 0 0 u := by
  refine ⟨_,Envelope.term (fun _ : Fin 0 => 0) (fun _ => 0) C hc
    (by simp) (by simp) (by simp) (by simp),?_⟩
  simpa only [monomial,Finset.univ_eq_empty,Finset.prod_empty,mul_one] using h

theorem field (L : Region) (i : Fin 2) (α : MultiIndex 3) :
    Bound (degree α) (if i = 1 then 1 else 0) 1 1
      (fun Z : Slice L => Mixed.derivs axis α (Z.field i)) := by
  refine ⟨_,Envelope.term (fun _ : Fin 1 => α) (fun _ => i) 1 zero_le_one
    (by simp) (by simp) (by simp) (by simp),?_⟩
  intro Z x
  simp [monomial,Tame.factor,Mixed.derivs_axis]

theorem V_jet (L : Region) (α : MultiIndex 3) :
    Bound (degree α) 0 1 1 (fun Z : Slice L => Mixed.derivs axis α Z.V) :=
  field L 0 α

theorem Y_jet (L : Region) (α : MultiIndex 3) :
    Bound (degree α) 1 1 1 (fun Z : Slice L => Mixed.derivs axis α Z.Y) :=
  field L 1 α

variable [NormedSpace ℝ V] [NormedSpace ℝ W]

theorem linear (hu : Bound d y n m u) (A : V →L[ℝ] W) :
    Bound d y n m (fun Z x => A (u Z x)) := by
  obtain ⟨e,he,h⟩ := hu
  exact ⟨_,he.scale (norm_nonneg A),fun Z x =>
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h Z x) (norm_nonneg A))⟩

theorem apply {A : Slice L → Domain → V →L[ℝ] W}
    (hA : Bound d y n m A) (hu : Bound d' y' n' m' u) :
    Bound (d+d') (y+y') (n+n') (m+m') (fun Z x => A Z x (u Z x)) := by
  obtain ⟨e,he,h⟩ := hA
  obtain ⟨f,hf,k⟩ := hu
  exact ⟨_,he.mul hf,fun Z x => ((A Z x).le_opNorm _).trans
    (mul_le_mul (h Z x) (k Z x) (norm_nonneg _) (he.nonneg Z x))⟩

end Bound
end Curvature.Einstein.Iteration.Commutator
