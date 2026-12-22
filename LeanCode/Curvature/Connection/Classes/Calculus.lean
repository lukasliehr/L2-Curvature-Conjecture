import Curvature.Connection.Classes.Quadratic

/-!
# Calculus of the temporal source classes

Definitions `st:connection:classes` and `st:fd040-1:sources`. This module
collects the classes of all first derivatives of the connection coefficients
and the product types contained in the two source families. A derivative acts
on real spans, since real constants are its only constant coefficients.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

open Family

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

variable {B : Type*} [CommRing B] [Algebra ℝ B] {E : FrameAlgebra B}
    {K : Type*} [CommRing K] [Algebra K B] {S S' S'' : Family} {x y z : B}

/-! ### Inclusions of classes -/

theorem add_le {N : Submodule K B} (h : E.cls K S ≤ N) (h' : E.cls K S' ≤ N) :
    E.cls K (S + S') ≤ N := by
  rw [E.cls_union]
  exact sup_le h h'

theorem mul_le {N : Submodule K B} (h : ∀ x ∈ E.cls K S, ∀ y ∈ E.cls K S', x * y ∈ N) :
    E.cls K (S * S') ≤ N := by
  rw [E.cls_prod]
  exact Submodule.mul_le.mpr h

/-- Multiplication by a fixed element, tested on the two kinds of families. -/
theorem mul_mem_of {N : Submodule K B}
    (h : E.cls K S ≤ N.comap (LinearMap.mulLeft K x)) (hy : y ∈ E.cls K S) : x * y ∈ N := h hy

theorem T_mem (hx : x ∈ E.cls ℝ S) : E.T x ∈ E.cls ℝ S.T := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨h, rfl⟩ := hu
    exact E.value_mem ℝ S.T h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hu

theorem d_mem (i : Fin 3) (hx : x ∈ E.cls ℝ S) : E.d i x ∈ E.cls ℝ S.d := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨h, rfl⟩ := hu
    exact E.value_mem ℝ S.d (i, h)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hu

/-- The product rule for the normal derivative of a real class. -/
theorem T_prod (hx : x ∈ E.cls ℝ (S * S')) : E.T x ∈ E.cls ℝ (S.T * S' + S * S'.T) := by
  rw [E.cls_prod] at hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem u hu v hv =>
    rw [der_mul]
    exact Submodule.add_mem _ (mem_left (mem_mul (T_mem hu) hv))
      (mem_right (mem_mul hu (T_mem hv)))
  | add u _ v _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv

theorem T_union_le : E.cls K (S + S').T ≤ E.cls K (S.T + S'.T) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨h | h, rfl⟩
  exacts [mem_left (E.value_mem K S.T h), mem_right (E.value_mem K S'.T h)]

theorem T_left (hx : x ∈ E.cls K S.T) : x ∈ E.cls K (S + S').T := by
  refine (Submodule.span_le (p := E.cls K (S + S').T)).mpr ?_ hx
  rintro _ ⟨h, rfl⟩
  exact E.value_mem K (S + S').T (.inl h)

theorem T_right (hx : x ∈ E.cls K S'.T) : x ∈ E.cls K (S + S').T := by
  refine (Submodule.span_le (p := E.cls K (S + S').T)).mpr ?_ hx
  rintro _ ⟨h, rfl⟩
  exact E.value_mem K (S + S').T (.inr h)

theorem d_left (hx : x ∈ E.cls K S.d) : x ∈ E.cls K (S + S').d := by
  refine (Submodule.span_le (p := E.cls K (S + S').d)).mpr ?_ hx
  rintro _ ⟨h, rfl⟩
  exact E.value_mem K (S + S').d (h.1, .inl h.2)

theorem d_right (hx : x ∈ E.cls K S'.d) : x ∈ E.cls K (S + S').d := by
  refine (Submodule.span_le (p := E.cls K (S + S').d)).mpr ?_ hx
  rintro _ ⟨h, rfl⟩
  exact E.value_mem K (S + S').d (h.1, .inr h.2)

/-! ### Matrix operations with a target class -/

theorem lie_in {N : Submodule K B} {U V : Mat₄ B} (hU : ∀ u v, U u v ∈ E.cls K S)
    (hV : ∀ u v, V u v ∈ E.cls K S') (h : ∀ x ∈ E.cls K S, ∀ y ∈ E.cls K S', x * y ∈ N)
    (u v : Fin 4) : ⁅U, V⁆ u v ∈ N := mul_le h (mem_lie hU hV u v)

/-- The same rule with the order of the two factors exchanged in the target. -/
theorem lie_in' {N : Submodule K B} {U V : Mat₄ B} (hU : ∀ u v, U u v ∈ E.cls K S)
    (hV : ∀ u v, V u v ∈ E.cls K S') (h : ∀ x ∈ E.cls K S, ∀ y ∈ E.cls K S', y * x ∈ N)
    (u v : Fin 4) : ⁅U, V⁆ u v ∈ N :=
  lie_in hU hV (fun x hx y hy => by rw [mul_comm]; exact h x hx y hy) u v

/-! ### Values and first derivatives of the connection coefficients -/

section Atoms
variable (E K)

theorem F_mem (μ ν u v : Fin 4) : E.F μ ν u v ∈ E.cls K curv := E.value_mem K curv (μ, ν, u, v)

theorem T_space_mem (i : Fin 3) (u v : Fin 4) : E.T (E.A i.succ u v) ∈ E.cls K space.T :=
  E.value_mem K space.T (i, u, v)
theorem T_time_mem (u v : Fin 4) : E.T (E.A 0 u v) ∈ E.cls K time.T := E.value_mem K time.T (u, v)
theorem d_space_mem (l i : Fin 3) (u v : Fin 4) : E.d l (E.A i.succ u v) ∈ E.cls K space.d :=
  E.value_mem K space.d (l, i, u, v)
theorem d_time_mem (l : Fin 3) (u v : Fin 4) : E.d l (E.A 0 u v) ∈ E.cls K time.d :=
  E.value_mem K time.d (l, u, v)
theorem dT_time_mem (l : Fin 3) (u v : Fin 4) : E.d l (E.T (E.A 0 u v)) ∈ E.cls K time.T.d :=
  E.value_mem K time.T.d (l, u, v)
theorem lapse_mem (l : Fin 3) : E.d l (E.T E.n) ∈ E.cls K Family.lapse :=
  E.value_mem K Family.lapse l

theorem T_k_mem (i j : Fin 3) : E.T (E.k i j) ∈ E.cls K space.T := by
  rw [k, map_neg]
  exact Submodule.neg_mem _ (E.T_space_mem K i j.succ 0)
theorem T_r_mem (i l j : Fin 3) : E.T (E.r i l j) ∈ E.cls K space.T :=
  E.T_space_mem K i l.succ j.succ
theorem T_β_mem (l : Fin 3) : E.T (E.β l) ∈ E.cls K space.T := by
  rw [β, map_sum]
  exact Submodule.sum_mem _ fun i _ => E.T_r_mem K i l i

theorem d_k_mem (l i j : Fin 3) : E.d l (E.k i j) ∈ E.cls K space.d := by
  rw [k, map_neg]
  exact Submodule.neg_mem _ (E.d_space_mem K l i j.succ 0)
theorem d_r_mem (m i l j : Fin 3) : E.d m (E.r i l j) ∈ E.cls K space.d :=
  E.d_space_mem K m i l.succ j.succ
theorem d_β_mem (m l : Fin 3) : E.d m (E.β l) ∈ E.cls K space.d := by
  rw [β, map_sum]
  exact Submodule.sum_mem _ fun i _ => E.d_r_mem K m i l i

theorem accel_time (i : Fin 3) : E.a i ∈ E.cls K conn := mem_right (E.a_mem K i)
theorem k_conn (i j : Fin 3) : E.k i j ∈ E.cls K conn := mem_left (E.k_mem K i j)
theorem β_conn (l : Fin 3) : E.β l ∈ E.cls K conn := mem_left (E.β_mem K l)
theorem r_conn (i l j : Fin 3) : E.r i l j ∈ E.cls K conn := mem_left (E.r_mem K i l j)
theorem q_conn (l j : Fin 3) : E.q l j ∈ E.cls K conn := mem_right (E.q_mem K l j)

/-- The scalar in the leaf divergence has the acceleration tag. -/
theorem trace_mem (i : Fin 3) : E.a i - E.β i ∈ E.cls K (space + accel) :=
  Submodule.sub_mem _ (mem_right (E.accel_mem K i)) (mem_left (E.β_mem K i))
theorem trace_conn (i : Fin 3) : E.a i - E.β i ∈ E.cls K conn :=
  Submodule.sub_mem _ (E.accel_time K i) (E.β_conn K i)

end Atoms

/-! ### Product types in the two source families -/

/-- The common last factor of the third summand of `F₁`. -/
abbrev tail : Family := curv + space.full + time.d + conn * conn

theorem F₂_curv (hx : x ∈ E.cls K (space + accel)) (hy : y ∈ E.cls K curv) :
    x * y ∈ E.cls K F₂ := mem_left (mem_left (mem_mul hx (mem_left hy)))
theorem F₂_T (hx : x ∈ E.cls K (space + accel)) (hy : y ∈ E.cls K conn.T) :
    x * y ∈ E.cls K F₂ := mem_left (mem_left (mem_mul hx (mem_right (mem_left hy))))
theorem F₂_d (hx : x ∈ E.cls K (space + accel)) (hy : y ∈ E.cls K conn.d) :
    x * y ∈ E.cls K F₂ := mem_left (mem_left (mem_mul hx (mem_right (mem_right hy))))
theorem F₂_time_T (hx : x ∈ E.cls K time) (hy : y ∈ E.cls K space.T) :
    x * y ∈ E.cls K F₂ := mem_left (mem_right (mem_mul hx (mem_left hy)))
theorem F₂_time_curv (hx : x ∈ E.cls K time) (hy : y ∈ E.cls K curv) :
    x * y ∈ E.cls K F₂ := mem_left (mem_right (mem_mul hx (mem_right hy)))
theorem F₂_cubic (hx : x ∈ E.cls K (conn * conn)) (hy : y ∈ E.cls K conn) :
    x * y ∈ E.cls K F₂ := mem_right (mem_mul hx hy)

theorem F₁_curv (hx : x ∈ E.cls K time.d) (hy : y ∈ E.cls K curv) :
    x * y ∈ E.cls K F₁ := mem_left (mem_left (mem_mul hx (mem_left hy)))
theorem F₁_dT (hx : x ∈ E.cls K (space + accel)) (hy : y ∈ E.cls K time.T.d) :
    x * y ∈ E.cls K F₁ := mem_left (mem_right (mem_mul hx (mem_left hy)))
theorem F₁_T (hx : x ∈ E.cls K (space + accel)) (hy : y ∈ E.cls K conn)
    (hz : z ∈ E.cls K time.T) : x * (y * z) ∈ E.cls K F₁ :=
  mem_left (mem_right (mem_mul hx (mem_right (mem_mul hy hz))))
theorem F₁_tail (hx : x ∈ E.cls K (Family.lapse + conn * conn)) (hy : y ∈ E.cls K tail) :
    x * y ∈ E.cls K F₁ := mem_right (mem_mul hx hy)

theorem tail_curv (hx : x ∈ E.cls K curv) : x ∈ E.cls K tail := mem_left (mem_left (mem_left hx))
theorem tail_T (hx : x ∈ E.cls K space.T) : x ∈ E.cls K tail :=
  mem_left (mem_left (mem_right (mem_left hx)))
theorem tail_d (hx : x ∈ E.cls K space.d) : x ∈ E.cls K tail :=
  mem_left (mem_left (mem_right (mem_right hx)))
theorem tail_time (hx : x ∈ E.cls K time.d) : x ∈ E.cls K tail := mem_left (mem_right hx)
theorem tail_quad (hx : x ∈ E.cls K (conn * conn)) : x ∈ E.cls K tail := mem_right hx

/-- A quadratic factor followed by a term of the last family. -/
theorem F₁_quad (hx : x ∈ E.cls K conn) (hy : y ∈ E.cls K conn) (hz : z ∈ E.cls K tail) :
    x * (y * z) ∈ E.cls K F₁ := by
  rw [← mul_assoc]
  exact F₁_tail (mem_right (mem_mul hx hy)) hz

end Curvature.Connection.FrameAlgebra
