import Curvature.Initial.OverlapSpatial.Compose
import Curvature.Initial.OverlapSpatial.Space

/-!
# Induction on the number of time derivatives

A time letter can be commuted to the equation, costing at most two
spatial letters and reducing the time count in every derivative of the
graph. This uses no additional restriction on its size.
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

open Parabolic.Interior.Mixed (Bound jet_append smooth perm commute time_iff spatial_iff
  child_order order_length clocks_append)

def timeCost (K L : ℝ) (n : ℕ) := 4 * (2^n * cost K L n * K) + cost K L n

namespace Problem
variable (h : Problem M Λ) {x : Event}

theorem temporal (hx : x ∈ Q h.z ℓ) (hk : 0 ≤ K) (hl : 0 ≤ Λ n)
    (hu : Known h.p x n m (K*h.η)) (l : Word) (hn : l.length ≤ n) (ht : clocks l ≤ m) :
    |jet (none::l) h.p.r x| ≤ timeCost K (Λ n) n * h.η := by
  have hi := h.inside hx
  have hp := h.size.1
  obtain ⟨ha,hb,_,hc⟩ := h.coefficients x hx n
  have he (f : Coef) (hf : ∀ i ≤ n, length direction f i (h.p.graph x) ≤ Λ n) :
      All (h.p.graph x) n (Λ n) f :=
    fun k hk => (SpatialRemainders.length_le _ _ _ _).trans (hf _ hk)
  have h₀ := compose hi hk hl h.size hu le_rfl h.equation.source (he _ hb) hc l hn ht
  have hg := cost_nonneg hk hl n
  have term (i j : Fin 2) :
      |jet l (h.p.term h.A i j) x| ≤ 2^n * cost K (Λ n) n * K * h.η := by
    have hg' := he (entry h.A i j) fun k hk =>
      (SpatialRemainders.matrix_le h.A k _ i j).trans (ha k hk)
    have h₁ : Bound x l (h.p.eval (entry h.A i j)) (cost K (Λ n) n) := by
      intro v hv hv'
      simpa only [mul_one] using compose hi hk hl h.size hu h.size.2
        (h.equation.entry_smooth i j) hg' hg'.pure v (hv.trans hn) (hv'.trans ht)
    have h₂ : Bound x l (h.p.second i j) (K*h.η) := by
      intro v hv hv'
      rw [Graph.second,← jet_append]
      exact hu _ (by simp; omega) (by simp; omega)
    refine (Parabolic.Interior.Mixed.product h.p.opened
      (h.p.eval_smooth (h.equation.entry_smooth i j)) (h.p.second_smooth i j)
      hi hg h₁ h₂).trans ?_
    rw [mul_assoc _ K h.η]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hn) hg) (by positivity)
  have hs (i) : ContDiffOn ℝ ∞ (fun y => ∑ j, h.p.term h.A i j y) h.p.Ω :=
    ContDiffOn.sum fun j _ => h.equation.term_smooth i j
  have hs' : ContDiffOn ℝ ∞ (fun y => ∑ i, ∑ j, h.p.term h.A i j y) h.p.Ω :=
    ContDiffOn.sum fun i _ => hs i
  change |jet [none] (jet l h.p.r) x| ≤ _
  rw [commute h.p.opened h.p.smooth [none] l hi,
    Parabolic.Interior.Mixed.congr h.p.opened h.equation.expanded l hi]
  simp only [Parabolic.Interior.Mixed.add h.p.opened hs' (h.p.eval_smooth h.equation.source) l hi,
    Parabolic.Interior.Mixed.sum (fun i y => ∑ j, h.p.term h.A i j y) h.p.opened hs l hi,
    fun i => Parabolic.Interior.Mixed.sum (h.p.term h.A i) h.p.opened
      (h.equation.term_smooth i) l hi]
  simp only [Fin.sum_univ_two]
  exact (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (term 0 0) (term 0 1)))
      ((abs_add_le ..).trans (add_le_add (term 1 0) (term 1 1))))) h₀).trans_eq
        (by unfold timeCost; ring))

def Weighted (n m : ℕ) (K : ℝ) : Prop :=
  ∀ x ∈ Q h.z (ℓ/2), ∀ l : Word, order l ≤ n → clocks l ≤ m →
    |jet l h.p.r x| ≤ K * h.η

theorem next_time (hk : 1 ≤ K) (hl : ∀ j, 1 ≤ Λ j) (hw : h.Weighted n m K) :
    h.Weighted n (m+1) (max K (timeCost K (Λ (n-m-2)) (n-m-2))) := by
  intro x hx l hn ht
  rcases le_or_gt (clocks l) m with h₀|h₀
  · exact (hw x hx l hn h₀).trans (mul_le_mul_of_nonneg_right (le_max_left ..) h.size.1.le)
  obtain ⟨k,hp,ht',hlen⟩ := time_iff (Nat.ne_of_gt ((Nat.zero_le _).trans_lt h₀))
  have hi := Parabolic.Interior.subset h.z (by have := ell_pos; positivity : 0 ≤ ℓ/2)
    (by linarith [ell_pos] : ℓ/2 ≤ ℓ) hx
  rw [perm h.p.opened h.p.smooth hp (h.inside hi)]
  have he := h.temporal (K := K) (m := clocks k) (n := n-m-2) hi (zero_le_one.trans hk)
    (zero_le_one.trans (hl _))
  refine (he ?_ k (by unfold order at hn; omega) le_rfl).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) h.size.1.le)
  intro v hv hv'
  unfold order at hn
  exact hw x hx v (by unfold order; omega) (by omega)

end Problem

theorem time {δ : ℝ} (hk : 1 ≤ K) (hl : ∀ j, 1 ≤ Λ j)
    (hs : ∀ h : Problem M Λ, h.η ≤ δ → h.Spatial (ℓ/2) n K) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : Problem M Λ, h.η ≤ δ → h.Weighted n m C := by
  induction m with
  | zero =>
    refine ⟨K,hk,fun h hδ x hx l hn ht => ?_⟩
    obtain ⟨v,rfl⟩ := spatial_iff l (Nat.eq_zero_of_le_zero ht)
    exact (h.p.entry_bound x v).trans (hs h hδ x hx _ (by simpa [order] using hn))
  | succ m ih =>
    obtain ⟨D,hd,he⟩ := ih
    exact ⟨_,hd.trans (le_max_left ..),fun h hδ => h.next_time hd hl (he h hδ)⟩

theorem mixed (hm : 1 ≤ M) (hl : ∀ i, 1 ≤ Λ i) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ h : Problem M Λ, h.η ≤ δ → ∀ x ∈ Q h.z (ℓ/2), ∀ l : Word, l.length ≤ n →
        |jet l h.p.r x| ≤ C * h.η := by
  obtain ⟨δ,hδ,ha⟩ := spatial hm hl
  refine ⟨δ,hδ,fun n => ?_⟩
  obtain ⟨K,hk,hs⟩ := ha (2*n)
  obtain ⟨C,hc,he⟩ := time hk hl hs n
  exact ⟨C,hc,fun h hs x hx l hn =>
    he h hs x hx l ((order_length l).trans (by omega))
      ((Parabolic.Interior.Mixed.clocks_le l).trans hn)⟩

end Curvature.Initial.OverlapSpatial
