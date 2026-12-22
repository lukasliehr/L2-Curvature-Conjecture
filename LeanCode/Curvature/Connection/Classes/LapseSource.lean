import Curvature.Connection.Classes.Fluxes

/-!
# Sources from the differentiated lapse

Lemmas `st:fd040-1:lapse`, `st:fd040-1:lapse-second` and
`st:fd040-1:space-commutator` in a frame algebra. The lapse enters each
formula as a coefficient. Its spatial derivative is the lapse times the
acceleration, so two derivatives of `T n` stay in the source class after
multiplication by a spatial connection entry or an acceleration.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

open Family

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The source of the equation for `T n`, with every factor a component. -/
def lapseSource : B :=
  2 * E.n * ∑ i, ∑ j, E.k i j * E.F j.succ 0 i.succ 0 +
    2 * E.n * ∑ i, ∑ j, ∑ l, E.k i j * E.k j l * E.k l i -
    4 * E.n * ∑ i, ∑ j, E.k i j * (E.d i (E.a j) - ∑ l, E.r i l j * E.a l + E.a i * E.a j) -
    2 * E.n * ∑ i, E.a i * (E.T (E.a i) - ∑ j, E.R i j * E.a j) -
    2 * E.n * ∑ i, ∑ j, E.k i j * E.a i * E.a j

variable {E} in
theorem Vacuum.lap_T_n_source (h : Vacuum E) : E.lap (E.T E.n) = E.lapseSource := by
  have h1 : ∑ i, ∑ j, E.k i j * E.hessLeaf E.n i j = E.n *
      ∑ i, ∑ j, E.k i j * (E.d i (E.a j) - ∑ l, E.r i l j * E.a l + E.a i * E.a j) := by
    simp only [E.hess_n, Finset.mul_sum (a := (E.n : B)) (s := Finset.univ (α := Fin 3))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, E.a i * E.d i (E.T E.n) = E.n *
      ∑ i, E.a i * (E.T (E.a i) - ∑ j, E.R i j * E.a j) := by
    simp only [E.d_T_n, Finset.mul_sum (a := (E.n : B)) (s := Finset.univ (α := Fin 3))]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h.lap_T_n, h1, h2, lapseSource]
  simp only [el]
  ring

theorem lapseSource_mem : E.lapseSource ∈ E.cls E.laurent F₂ := by
  have hn (m : ℕ) [m.AtLeastTwo] : (OfNat.ofNat m : B) * E.n ∈ E.laurent :=
    E.laurent.mul_mem (ofNat_mem E.laurent m) E.n_mem
  have hk (i j : Fin 3) := E.k_conn E.laurent i j
  have ha (i : Fin 3) := E.accel_time E.laurent i
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
    (laurent_mul (hn 2) (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_))
    (laurent_mul (hn 2) (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.sum_mem _ fun l _ => ?_)))
    (laurent_mul (hn 4) (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)))
    (laurent_mul (hn 2) (Submodule.sum_mem _ fun i _ => ?_)))
    (laurent_mul (hn 2) (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_))
  · exact F₂_curv (mem_left (E.k_mem _ i j)) (E.F_mem _ _ _ _ _)
  · exact F₂_cubic (mem_mul (hk i j) (hk j l)) (hk l i)
  · rw [mul_add, mul_sub, Finset.mul_sum, ← mul_assoc]
    refine Submodule.add_mem _ (Submodule.sub_mem _
      (F₂_d (mem_left (E.k_mem _ i j)) (d_right (E.d_time_mem _ i j.succ 0)))
      (Submodule.sum_mem _ fun l _ => ?_)) (F₂_cubic (mem_mul (hk i j) (ha i)) (ha j))
    rw [← mul_assoc]
    exact F₂_cubic (mem_mul (hk i j) (E.r_conn _ i l j)) (ha l)
  · rw [mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _
      (F₂_T (mem_right (E.accel_mem _ i)) (T_right (E.T_time_mem _ i.succ 0)))
      (Submodule.sum_mem _ fun j _ => ?_)
    rw [← mul_assoc]
    exact F₂_cubic (mem_mul (ha i) (E.R_mem _ i j)) (ha j)
  · exact F₂_cubic (mem_mul (hk i j) (ha i)) (ha j)

/-- Two spatial derivatives of `T n`. -/
theorem dd_T_n (j m : Fin 3) : E.d j (E.d m (E.T E.n)) = E.n * E.d j (E.T (E.a m)) +
    E.n * E.a j * E.T (E.a m) - E.n * E.a j * ∑ p, E.R m p * E.a p -
    E.n * ∑ p, E.d j (E.R m p) * E.a p - E.n * ∑ p, E.R m p * E.d j (E.a p) := by
  rw [E.d_T_n, d_mul, E.d_n, map_sub, map_sum]
  simp only [d_mul, Finset.sum_add_distrib]
  ring

/-- Products of a tagged factor with second derivatives of `T n` are sources. -/
theorem lapse_second_le :
    E.cls E.laurent ((space + accel) * Family.lapse.d) ≤ E.cls E.laurent F₁ := by
  refine mul_le fun x hx y hy => ?_
  have hc : x ∈ E.cls E.laurent conn := add_le (S := space) (S' := accel)
    (fun _ h => mem_left h)
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact E.accel_time _ i)) hx
  refine mul_mem_of (x := x) (Submodule.span_le.mpr ?_) hy
  rintro _ ⟨⟨j, m⟩, rfl⟩
  change x * E.d j (E.d m (E.T E.n)) ∈ E.cls E.laurent F₁
  have he : x * E.d j (E.d m (E.T E.n)) = E.n * (x * E.d j (E.T (E.a m)) +
      x * (E.a j * E.T (E.a m)) - x * (E.a j * ∑ p, E.R m p * E.a p) -
      ∑ p, x * (E.a p * E.d j (E.R m p)) - ∑ p, x * (E.R m p * E.d j (E.a p))) := by
    simp only [E.dd_T_n, ← Finset.mul_sum, mul_comm (E.a _) (E.d j _)]
    ring
  rw [he]
  refine laurent_mul E.n_mem (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.add_mem _ (F₁_dT hx (E.dT_time_mem _ j m.succ 0))
      (F₁_T hx (E.accel_time _ j) (E.T_time_mem _ m.succ 0)))
    (F₁_quad hc (E.accel_time _ j) (tail_quad (E.R_a_mem _ m))))
    (Submodule.sum_mem _ fun p _ => F₁_quad hc (E.accel_time _ p) ?_))
    (Submodule.sum_mem _ fun p _ =>
      F₁_quad hc (E.R_mem _ m p) (tail_time (E.d_time_mem _ j p.succ 0))))
  rw [R, map_add]
  exact Submodule.add_mem _ (tail_d (E.d_k_mem _ j m p)) (tail_time (E.d_time_mem _ j _ _))

/-- Components of the bracket of two spatial frame fields. -/
def br (j m l : Fin 3) : B := E.r j l m - E.r m l j

/-- The source of the commutator with a spatial derivative. -/
def H_S (f : B) (m : Fin 3) : B := ∑ j, ∑ l, E.d j (E.br j m l) * E.d l f +
  ∑ j, ∑ l, E.br j m l * (E.d j (E.d l f) + E.d l (E.d j f)) + ∑ l, E.d m (E.β l) * E.d l f -
  ∑ j, ∑ l, E.β j * E.br j m l * E.d l f

theorem lap_d (f : B) (m : Fin 3) : E.lap (E.d m f) - E.d m (E.lap f) = E.H_S f m := by
  have hs (j : Fin 3) (x : B) : E.d j (E.d m x) = E.d m (E.d j x) +
      ∑ l, E.br j m l * E.d l x := E.space_space j m x
  have hj (j : Fin 3) : E.d j (E.d j (E.d m f)) = E.d m (E.d j (E.d j f)) +
      ∑ l, E.br j m l * E.d l (E.d j f) + (∑ l, E.d j (E.br j m l) * E.d l f +
        ∑ l, E.br j m l * E.d j (E.d l f)) := by
    rw [hs j f, map_add, hs j (E.d j f), map_sum]
    simp only [d_mul, Finset.sum_add_distrib]
  have hb (j : Fin 3) : E.β j * E.d j (E.d m f) = E.β j * E.d m (E.d j f) +
      ∑ l, E.β j * E.br j m l * E.d l f := by
    rw [hs j f, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  rw [E.lap_apply, E.lap_apply, map_sub, map_sum, map_sum, H_S]
  simp only [hj, hb, d_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem br_mem (K : Type*) [CommRing K] [Algebra K B] (j m l : Fin 3) :
    E.br j m l ∈ E.cls K space := Submodule.sub_mem _ (E.r_mem K j l m) (E.r_mem K m l j)

theorem H_S_mem (m : Fin 3) : E.H_S (E.T E.n) m ∈ E.cls E.laurent F₁ := by
  have hl (l : Fin 3) {x : B} (hx : x ∈ E.cls E.laurent tail) :
      x * E.d l (E.T E.n) ∈ E.cls E.laurent F₁ := by
    rw [mul_comm]
    exact F₁_tail (mem_left (E.lapse_mem _ l)) hx
  have hd (i l : Fin 3) : E.d i (E.d l (E.T E.n)) ∈ E.cls E.laurent Family.lapse.d :=
    E.value_mem _ Family.lapse.d (i, l)
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ => hl l (tail_d ?_))
    (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ => E.lapse_second_le
      (mem_mul (mem_left (E.br_mem _ j m l)) (Submodule.add_mem _ (hd j l) (hd l j)))))
    (Submodule.sum_mem _ fun l _ => hl l (tail_d (E.d_β_mem _ m l))))
    (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ => hl l (tail_quad
      (mem_mul (E.β_conn _ j) (mem_left (E.br_mem _ j m l)))))
  rw [br, map_sub]
  exact Submodule.sub_mem _ (E.d_r_mem _ j j l m) (E.d_r_mem _ j m l j)

end Curvature.Connection.FrameAlgebra
