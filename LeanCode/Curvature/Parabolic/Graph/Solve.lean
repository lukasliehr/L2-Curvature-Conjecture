import Curvature.Parabolic.SmoothFixed
import Curvature.Parabolic.HeatInverse
import Curvature.Parabolic.Coefficients.Time

/-!
# A smooth family of energy fixed points

Proposition 20.19 (`sc:parabolic:geometric-reduction`). The zero-trace
space is complete by the closedness of the two compatibility relations
and evaluation at zero. Thus one may solve on its original unit ball.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Solve
open Coefficients (CH CH_pos)
attribute [local instance 2000] HeatInverse.normedZero
open Energy (realZero realEquation Square)
open Sobolev (Hs)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 260000

variable {s : ℝ} {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {hT : 0 < T} {P : Set E}

abbrev S (hT : 0 < T) (ht : T ≤ 1) (s : ℝ) (d : ℕ) := HeatInverse.real hT (ht.trans (by norm_num)) s d

private theorem nine : (9:ℝ) ≤ CH := by
  unfold CH
  linarith [Real.add_one_le_exp (1:ℝ)]

private theorem solve_norm {X : Type*} [NormedAddCommGroup X] (u : X) {a : ℝ} (ha : 0 ≤ a)
    (hu : ‖u‖ ≤ 9 * a) : ‖u‖ ≤ CH * a := hu.trans (mul_le_mul_of_nonneg_right nine ha)

private theorem eq_of_unique {X : Type*} {P : X → Prop} {u : X} (v : X)
    (hu : P u) (hh : ∀ w, P w → w = u) : P v ↔ u = v :=
  ⟨fun h => (hh v h).symm,fun h => h ▸ hu⟩

theorem S_bound (ht : T ≤ 1) (f : Square T (Hs.realSpace s d ℝ)) : ‖S hT ht s d f‖ ≤ CH * ‖f‖ :=
  solve_norm _ (norm_nonneg f) (HeatInverse.real_inverse hT (ht.trans (by norm_num)) s d f).2.2

theorem equation_iff (ht : T ≤ 1) (w : ↥(realZero hT s d)) (f : Square T (Hs.realSpace s d ℝ)) :
    realEquation w.val f ↔ S hT ht s d f = w :=
  eq_of_unique (P := fun v : ↥(realZero hT s d) => realEquation v.val f) w
    (HeatInverse.real_inverse hT (ht.trans (by norm_num)) s d f).1
    (HeatInverse.real_inverse hT (ht.trans (by norm_num)) s d f).2.1

section
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

structure Fixed (P : Set E) (S : Y →L[ℝ] Z) (F : E → Z → Y)
    (w : E → Z) : Prop where
  smooth : ContDiffOn ℝ ∞ w P
  bound : ∀ p ∈ P, ‖w p‖ ≤ 1/2
  fixed : ∀ p ∈ P, S (F p (w p)) = w p
  unique : ∀ p ∈ P, ∀ v, ‖v‖ ≤ 1 → S (F p v) = v → v = w p

structure Estimates (P : Set E) (F : E → Z → Y) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun z : E × Z => F z.1 z.2) (P ×ˢ univ)
  radius : ∀ p ∈ P, ∀ z, ‖z‖ ≤ 1 → CH * ‖F p z‖ ≤ 1/2
  lip : ∀ p ∈ P, ∀ z, ‖z‖ ≤ 1 → ∀ v, ‖v‖ ≤ 1 →
    CH * ‖F p z - F p v‖ ≤ ‖z-v‖ / 4

theorem abstract_solve (S : Y →L[ℝ] Z) (S_bound : ∀ f, ‖S f‖ ≤ CH * ‖f‖)
    {F : E → Z → Y} (ho : IsOpen P)
    (h : Estimates P F) :
    ∃ w, Fixed P S F w := by
  obtain ⟨hs,hb,hl⟩ := h
  let Ψ := fun z : E × Z => S (F z.1 z.2)
  have hc : ContDiffOn ℝ ∞ Ψ (P ×ˢ univ) := S.contDiff.comp_contDiffOn hs
  have him (p) (hp : p ∈ P) (z : Z) (hz : ‖z‖ ≤ 1) :
      ‖Ψ (p,z)‖ ≤ 1/2 := (S_bound _).trans (hb p hp z hz)
  have hd (p) (hp : p ∈ P) (z : Z) (hz : ‖z‖ ≤ 1)
      (v : Z) (hv : ‖v‖ ≤ 1) : ‖Ψ (p,z)-Ψ (p,v)‖ ≤ ‖z-v‖ / 4 := by
    change ‖S (F p z)-S (F p v)‖ ≤ _
    rw [← map_sub]
    exact (S_bound _).trans (hl p hp z hz v hv)
  obtain ⟨w,hw,he⟩ := smooth_fixed ho hc him hd
  exact ⟨w,hw,fun p hp => (he p hp).2.1,fun p hp => (he p hp).1,
    fun p hp => (he p hp).2.2⟩

end

abbrev Solution (ht : T ≤ 1) (P : Set E) (F : E → ↥(realZero hT s d) → Square T (Hs.realSpace s d ℝ))
    (w : E → ↥(realZero hT s d)) := Fixed P (S hT ht s d) F w

variable {F : E → ↥(realZero hT s d) → Square T (Hs.realSpace s d ℝ)} {w : E → ↥(realZero hT s d)} {ht : T ≤ 1}

omit [CompleteSpace E] in
theorem Solution.equation (hw : Solution ht P F w) {p : E} (hp : p ∈ P) :
    realEquation (w p).val (F p (w p)) :=
  (equation_iff ht _ _).mpr (hw.fixed p hp)

omit [CompleteSpace E] in
theorem Solution.identify (hw : Solution ht P F w) {p : E} (hp : p ∈ P)
    (v : ↥(realZero hT s d)) (hv : ‖v‖ ≤ 1) (he : realEquation v.val (F p v)) : v = w p :=
  hw.unique p hp v hv ((equation_iff ht v _).mp he)

private theorem energy_solve {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (i : Y →L[ℝ] X) (j : Z →L[ℝ] Y) (hT : 0 < T)
    (S : Square T X →L[ℝ] Energy.zero hT i j)
    (hn : ∀ f, ‖S f‖ ≤ CH * ‖f‖)
    {G : E → Energy.zero hT i j → Square T X}
    (ho : IsOpen P) (h : Estimates P G) :
    ∃ w, Fixed P S G w :=
  abstract_solve S hn ho h

theorem solve (ht : T ≤ 1) (ho : IsOpen P)
    (h : Estimates P F) :
    ∃ w, Fixed P (S hT ht s d) F w :=
  energy_solve (realLower (by linarith : s ≤ s+1) d ℝ) (realLower (by linarith : s+1 ≤ s+2) d ℝ)
    hT (S hT ht s d)
    (S_bound (hT := hT) (s := s) (d := d) ht) ho h

end Curvature.Parabolic.Graph.Solve
