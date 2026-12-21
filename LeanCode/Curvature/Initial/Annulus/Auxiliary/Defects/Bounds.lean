import Curvature.Initial.Annulus.Auxiliary.Basic
import Curvature.Parabolic.Continuation.Setting
import Curvature.Initial.Continuity.Frame
import Curvature.Weighted.MatrixInverse
import Curvature.Parabolic.GraphCoefficients.Inverse

/-!
# Uniform Cartesian estimates on the annulus

In Lemma 46.3 (`st:initial-defects:aux`) a single constant is
chosen before the metric, tensor, size and point. Multiplying
a small factor by a bounded one preserves its scale through
all indicated coordinate derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Defects

open Parabolic.Graph (Field Ambient)
open Parabolic
open Extension.Radial (partial₁)
open Sobolev (axis)

structure Sample (L : ℝ) where
  g : Field
  k : Field
  h : Continuation.Data 1 (1/2) 2 g k
  ε : ℝ
  pos : 0 ≤ ε
  small : ε ≤ 1
  norm : annularNorm g k 3 ≤ ENNReal.ofReal (L*ε)
  vanish : ∀ x : Ambient, ‖x‖ ≤ 3/4 ∨ 1 ≤ ‖x‖ → E g k x = 0 ∧ J g k x = 0

abbrev Family (L : ℝ) := Sample L → Ambient → ℝ

variable {L : ℝ} {a : Sample L → ℝ} {f g : Family L} {n : ℕ}

def diff (i : Fin 3) (f : Family L) : Family L := fun D => partial₁ i (f D)

structure Value (a : Sample L → ℝ) (f : Family L) : Prop where
  smooth : ∀ D, ContDiff ℝ ∞ (f D)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ D x, x ∈ shell → |f D x| ≤ C * a D

theorem Value.add (hf : Value a f) (hg : Value a g) :
    Value a (fun D x => f D x + g D x) where
  smooth D := (hf.smooth D).add (hg.smooth D)
  bound := by
    obtain ⟨C,hC,hc⟩ := hf.bound
    obtain ⟨B,hB,hb⟩ := hg.bound
    refine ⟨C+B,add_nonneg hC hB,fun D x hx => ?_⟩
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (hc D x hx) (hb D x hx))

theorem Value.neg (hf : Value a f) : Value a (fun D x => -f D x) where
  smooth D := (hf.smooth D).neg
  bound := by simpa only [abs_neg] using hf.bound

theorem Value.mul (hf : Value a f) (hg : Value (fun _ => 1) g) :
    Value a (fun D x => f D x * g D x) where
  smooth D := (hf.smooth D).mul (hg.smooth D)
  bound := by
    obtain ⟨C,hC,hc⟩ := hf.bound
    obtain ⟨B,hB,hb⟩ := hg.bound
    refine ⟨C*B,mul_nonneg hC hB,fun D x hx => ?_⟩
    rw [abs_mul,mul_right_comm]
    exact mul_le_mul (hc D x hx) ((hb D x hx).trans_eq (mul_one _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hc D x hx))

def Bounds (a : Sample L → ℝ) (f : Family L) : ℕ → Prop
  | 0 => Value a f
  | n+1 => Value a f ∧ ∀ i, Bounds a (diff i f) n

abbrev Small (f : Family L) (n : ℕ) := Bounds Sample.ε f n
abbrev Limited (f : Family L) (n : ℕ) := Bounds (fun _ => 1) f n

namespace Bounds

theorem value (h : Bounds a f n) : Value a f := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem smooth (h : Bounds a f n) (D : Sample L) : ContDiff ℝ ∞ (f D) := h.value.smooth D

theorem lower (h : Bounds a f (n+1)) : Bounds a f n := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun i => ih (h.2 i)⟩

theorem deriv (h : Bounds a f (n+1)) (i : Fin 3) : Bounds a (diff i f) n := h.2 i

theorem limited (h : Small f n) : Limited f n := by
  have hb (g : Family L) (h : Value Sample.ε g) : Value (fun _ => 1) g := by
    obtain ⟨C,hC,hc⟩ := h.bound
    exact ⟨h.smooth,C,hC,fun D x hx => (hc D x hx).trans
      (mul_le_mul_of_nonneg_left D.small hC)⟩
  induction n generalizing f with
  | zero => exact hb _ h
  | succ n ih => exact ⟨hb _ h.1,fun i => ih (h.2 i)⟩

theorem add (hf : Bounds a f n) (hg : Bounds a g n) :
    Bounds a (fun D x => f D x + g D x) n := by
  induction n generalizing f g with
  | zero => exact hf.value.add hg.value
  | succ n ih =>
    refine ⟨hf.value.add hg.value,fun i => ?_⟩
    have he : diff i (fun D x => f D x + g D x) =
        (fun D x => diff i f D x + diff i g D x) := by
      funext D x
      exact DFunLike.congr_fun (((hf.smooth D).differentiable (by simp) x).hasFDerivAt.add
        ((hg.smooth D).differentiable (by simp) x).hasFDerivAt).fderiv (axis i)
    rw [he]
    exact ih (hf.2 i) (hg.2 i)

theorem neg (hf : Bounds a f n) : Bounds a (fun D x => -f D x) n := by
  induction n generalizing f with
  | zero => exact hf.value.neg
  | succ n ih =>
    refine ⟨hf.value.neg,fun i => ?_⟩
    have he : diff i (fun D x => -f D x) = fun D x => -diff i f D x := by
      funext D x
      exact DFunLike.congr_fun ((hf.smooth D).differentiable (by simp) x).hasFDerivAt.neg.fderiv
        (axis i)
    rw [he]
    exact ih (hf.2 i)

theorem sub (hf : Bounds a f n) (hg : Bounds a g n) :
    Bounds a (fun D x => f D x - g D x) n := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Bounds a f n) (hg : Limited g n) :
    Bounds a (fun D x => f D x * g D x) n := by
  induction n generalizing f g with
  | zero => exact hf.value.mul hg.value
  | succ n ih =>
    refine ⟨hf.value.mul hg.value,fun i => ?_⟩
    have he : diff i (fun D x => f D x * g D x) = fun D x =>
        f D x * diff i g D x + diff i f D x * g D x := by
      funext D x
      unfold diff partial₁
      rw [fderiv_fun_mul ((hf.smooth D).differentiable (by simp) x)
        ((hg.smooth D).differentiable (by simp) x),_root_.add_apply,
        _root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm (g D x)]
    rw [he]
    exact (ih hf.lower (hg.2 i)).add (ih (hf.2 i) hg.lower)

theorem left (hf : Limited f n) (hg : Bounds a g n) :
    Bounds a (fun D x => f D x * g D x) n := by
  simp_rw [mul_comm (f _ _)]
  exact hg.mul hf

theorem const (a : ℝ) (n : ℕ) : Limited (L := L) (fun _ _ => a) n := by
  have h (c : ℝ) : Value (L := L) (fun _ => 1) (fun _ _ => c) :=
    ⟨fun _ => contDiff_const, |c|,abs_nonneg _,fun _ _ _ => (mul_one _).ge⟩
  induction n generalizing a with
  | zero => exact h a
  | succ n ih =>
    refine ⟨h a,fun i => ?_⟩
    rw [show diff (L := L) i (fun _ _ => a) = fun _ _ => 0 by
      funext D x; simp [diff,partial₁]]
    exact ih 0

theorem sum {ι : Type*} [Fintype ι] [Nonempty ι] {u : ι → Family L}
    (hu : ∀ i, Bounds a (u i) n) :
    Bounds a (fun D x => ∑ i, u i D x) n := by
  classical
  suffices hh : ∀ s : Finset ι, s.Nonempty → Bounds a (fun D x => ∑ i ∈ s, u i D x) n from
    hh _ Finset.univ_nonempty
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro _
    simp only [Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa using hu i
    exact (hu i).add (ih hs)

end Bounds
end Curvature.Initial.Annulus.Auxiliary.Defects
