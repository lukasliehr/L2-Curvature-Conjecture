import Curvature.Initial.OverlapSpatial.Chain

/-!
# Weighted bounds for the mixed coefficient derivatives

The explicit partials of the source carry a factor of the data size.
Every non-explicit term in the chain rule retains at least one
derivative of the graph, which provides the same factor.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.OverlapSpatial
open Parabolic.Interior (Event Q D Elliptic)
open Parabolic.Interior.Mixed (Letter Word jet clocks order)
open Parabolic.Graph (Field Ambient Label Plane)
open SpatialRemainders (Graph Coef Source MatrixCoef matrixLength entry length flag
  direction Y B P der Index)
open OverlapCylinder (ℓ ell_pos)
open Sobolev (directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {M K L η r R : ℝ} {Λ : ℕ → ℝ} {m n : ℕ}

open Parabolic.Interior.Mixed (Bound jet_append smooth clocks_append)
open SpatialRemainders (outer_append)

def All (z : Source) (n : ℕ) (L : ℝ) (f : Coef) :=
  ∀ l : List Index, l.length ≤ n → |directional (l.map direction) f z| ≤ L

def Pure (z : Source) (n : ℕ) (L : ℝ) (f : Coef) :=
  ∀ l : Word, l.length ≤ n → |directional (l.map direct) f z| ≤ L

theorem All.pure {z : Source} {f : Coef} (h : All z n L f) : Pure z n (L*1) f := by
  intro l hl
  rw [mul_one]
  simpa only [List.map_map,direct,Function.comp_def] using!
    h (l.map (Sum.inl : Letter → Index)) (by simpa)

theorem All.next {z : Source} {f : Coef} (h : All z (n+1) L f) (i : Index) :
    All z n L (der (direction i) f) := by
  intro l hl
  rw [← outer_append]
  have he := h (l++[i]) (by simpa)
  simpa only [List.map_append,List.map_singleton] using he

theorem Pure.next {z : Source} {f : Coef} (h : Pure z (n+1) L f) (i : Letter) :
    Pure z n L (der (direct i) f) := by
  intro l hl
  rw [← outer_append]
  have he := h (l++[i]) (by simpa)
  simpa only [List.map_append,List.map_singleton] using he

def Known (p : Graph) (x : Event) (n t : ℕ) (v : ℝ) :=
  ∀ l : Word, l.length ≤ n+2 → clocks l ≤ t → |jet l p.r x| ≤ v

def cost (K L : ℝ) : ℕ → ℝ
  | 0 => L
  | n+1 => cost K L n + 3 * (2^n * cost K L n * K)

theorem cost_nonneg (hk : 0 ≤ K) (hl : 0 ≤ L) (n : ℕ) : 0 ≤ cost K L n := by
  induction n with
  | zero => exact hl
  | succ n ih => rw [cost]; positivity

theorem cost_le (hk : 0 ≤ K) (hl : 0 ≤ L) (n : ℕ) : L ≤ cost K L n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := cost_nonneg hk hl n
    rw [cost]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem compose {p : Graph} {x : Event} (hx : x ∈ p.Ω) {t : ℕ}
    (hk : 0 ≤ K) (hl : 0 ≤ L) (he : η ∈ Ioc 0 1)
    (hu : Known p x n t (K*η)) {f : Coef} {d : ℝ} (hd : η ≤ d)
    (hf : ContDiffOn ℝ ∞ f p.O) (ha : All (p.graph x) n L f)
    (hb : Pure (p.graph x) n (L*d) f) (l : Word) (hn : l.length ≤ n) (ht : clocks l ≤ t) :
    |jet l (p.eval f) x| ≤ cost K L n * d := by
  have hp := he.1
  induction n generalizing f d l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst l
    exact hb [] le_rfl
  | succ n ih =>
    have hd' := he.1.le.trans hd
    have hc := cost_nonneg hk hl n
    have hu' : Known p x n t (K*η) := fun j hj => hu j (by omega)
    induction l using List.reverseRecOn with
    | nil =>
      exact (hb [] (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_right (cost_le hk hl _) hd')
    | append_singleton l i _ =>
      rw [List.length_append,List.length_singleton] at hn
      rw [clocks_append] at ht
      have hv : clocks l ≤ t := by omega
      have h₀ := ih hu' hd (p.der_smooth hf (direct i)) (ha.next (.inl i))
        (hb.next i) l (by omega) hv
      have term (a : Index) (v : Word) (hv' : v.length ≤ 2) (hc' : clocks v = clocks [i]) :
          |jet l (fun y => p.eval (der (direction a) f) y * jet v p.r y) x| ≤
            2^n * cost K L n * K * d := by
        have h₁ : Bound x l (p.eval (der (direction a) f)) (cost K L n) := by
          intro j hj hj'
          simpa only [mul_one] using ih hu' he.2 (p.der_smooth hf _) (ha.next a)
            (ha.next a).pure j (by omega) (by omega)
        have h₂ : Bound x l (jet v p.r) (K*d) := by
          intro j hj hj'
          rw [← jet_append]
          exact (hu _ (by rw [List.length_append]; omega)
            (by rw [clocks_append]; omega)).trans (mul_le_mul_of_nonneg_left hd hk)
        refine (Parabolic.Interior.Mixed.product p.opened (p.eval_smooth (p.der_smooth hf _))
          (smooth p.opened p.smooth _) hx hc h₁ h₂).trans ?_
        rw [mul_assoc _ K d]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) hc) (by positivity)
      have h₁ := term (.inr none) [i] (by simp) rfl
      have h₂ (a) := term (.inr (some a)) [i,some a] (by simp) (by cases i <;> simp)
      rw [Chain.expanded p hf hx,Fin.sum_univ_two,cost]
      exact (abs_add_le ..).trans ((add_le_add
        ((abs_add_le ..).trans (add_le_add h₀ h₁))
        ((abs_add_le ..).trans (add_le_add (h₂ 0) (h₂ 1)))).trans_eq (by ring))

end Curvature.Initial.OverlapSpatial
