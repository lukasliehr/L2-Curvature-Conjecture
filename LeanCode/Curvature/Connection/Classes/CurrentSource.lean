import Curvature.Connection.Classes.Calculus
import Curvature.Connection.Equations.Components

/-!
# Sources from the current and the cubic matrix

The class statements in Lemma `st:connection:J-spatial` and Proposition
`st:connection:q-equation`, and Lemmas `st:fd040-1:current` and
`st:fd040-1:cubic`, in a frame algebra. The spatial current is a sum of
products with a distinguished spatial or temporal factor. Multiplying by the
trace in the leaf divergence raises the degree and keeps that factor.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

open Family

variable {B : Type*} [CommRing B] [Algebra ℝ B] {E : FrameAlgebra B}
    (K : Type*) [CommRing K] [Algebra K B] {x y : B}

/-- The products occurring in the spatial current. -/
abbrev currentFamily : Family :=
  space * (space.d + time.T + curv) + time * (space.T + curv) + conn * conn * conn

variable {K} in
/-- To include the class of the current, test its six kinds of products. -/
theorem current_le {N : Submodule K B}
    (h₁ : ∀ x ∈ E.cls K space, ∀ y ∈ E.cls K space.d, x * y ∈ N)
    (h₂ : ∀ x ∈ E.cls K space, ∀ y ∈ E.cls K time.T, x * y ∈ N)
    (h₃ : ∀ x ∈ E.cls K space, ∀ y ∈ E.cls K curv, x * y ∈ N)
    (h₄ : ∀ x ∈ E.cls K time, ∀ y ∈ E.cls K space.T, x * y ∈ N)
    (h₅ : ∀ x ∈ E.cls K time, ∀ y ∈ E.cls K curv, x * y ∈ N)
    (h₆ : ∀ x ∈ E.cls K (conn * conn), ∀ y ∈ E.cls K conn, x * y ∈ N) :
    E.cls K currentFamily ≤ N :=
  add_le (add_le
    (mul_le fun x hx _ hy => mul_mem_of (x := x) (add_le (add_le (h₁ x hx) (h₂ x hx)) (h₃ x hx)) hy)
    (mul_le fun x hx _ hy => mul_mem_of (x := x) (add_le (h₄ x hx) (h₅ x hx)) hy)) (mul_le h₆)

theorem column_mem (μ ν u v : Fin 4) :
    (∑ l, E.A μ l ν • E.A l) u v ∈ E.cls K (conn * conn) := by
  rw [Matrix.sum_apply]
  exact Submodule.sum_mem _ fun l _ => mem_mul (E.A_mem K μ l ν) (E.A_mem K l u v)

/-- The class of the spatial current in a Coulomb frame with zero momentum. -/
theorem J_mem (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (i : Fin 3) (u v : Fin 4) :
    E.J i.succ u v ∈ E.cls K currentFamily := by
  have h₁ {x y : B} (hx : x ∈ E.cls K space) (hy : y ∈ E.cls K (space.d + time.T + curv)) :
      x * y ∈ E.cls K currentFamily := mem_left (mem_left (mem_mul hx hy))
  have h₂ {x y : B} (hx : x ∈ E.cls K time) (hy : y ∈ E.cls K (space.T + curv)) :
      x * y ∈ E.cls K currentFamily := mem_left (mem_right (mem_mul hx hy))
  have h₃ {x y : B} (hx : x ∈ E.cls K conn) (hy : y ∈ E.cls K (conn * conn)) :
      y * x ∈ E.cls K currentFamily := mem_right (mem_mul hy hx)
  rw [E.J_succ]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply (s := Finset.univ (α := Fin 3))]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_)
    (Submodule.sum_mem _ fun j _ => ?_)) (Submodule.sum_mem _ fun j _ => ?_)) ?_)
    (Submodule.sum_mem _ fun j _ => ?_)
  · exact lie_in' (E.T_time_mem K) (E.space_mem K i)
      (fun x hx y hy => h₁ hy (mem_left (mem_right hx))) u v
  · exact lie_in (P_mem K hc hm) (E.A_mem K i.succ) (fun x hx y hy => h₃ hy hx) u v
  · exact lie_in (E.time_mem K) (E.T_space_mem K i) (fun x hx y hy => h₂ hx (mem_left hy)) u v
  · exact lie_in' (E.A_mem K 0) (column_mem K 0 i.succ) (fun x hx y hy => h₃ hx hy) u v
  · exact lie_in (E.space_mem K j) (E.d_space_mem K j i)
      (fun x hx y hy => h₁ hx (mem_left (mem_left hy))) u v
  · exact lie_in' (E.A_mem K j.succ) (column_mem K j.succ i.succ) (fun x hx y hy => h₃ hx hy) u v
  · exact lie_in (E.time_mem K) (E.F_mem K 0 i.succ) (fun x hx y hy => h₂ hx (mem_right hy)) u v
  · exact lie_in (E.space_mem K j) (E.F_mem K j.succ i.succ)
      (fun x hx y hy => h₁ hx (mem_right hy)) u v

/-- The spatial current belongs to the class of fluxes. -/
theorem J_flux (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (i : Fin 3) (u v : Fin 4) :
    E.J i.succ u v ∈ E.cls K F₂ :=
  current_le (fun _ hx _ hy => F₂_d (mem_left hx) (d_left hy))
    (fun _ hx _ hy => F₂_T (mem_left hx) (T_right hy))
    (fun _ hx _ hy => F₂_curv (mem_left hx) hy) (fun _ hx _ hy => F₂_time_T hx hy)
    (fun _ hx _ hy => F₂_time_curv hx hy) (fun _ hx _ hy => F₂_cubic hx hy) (J_mem K hc hm i u v)

/-- The source left by the leaf divergence of the current. -/
def H_J (E : FrameAlgebra B) : Matrix (Fin 4) (Fin 4) B :=
  ∑ i : Fin 3, (E.a i - E.β i) • E.J i.succ

theorem H_J_mem (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (u v : Fin 4) :
    E.H_J u v ∈ E.cls K F₁ := by
  rw [H_J, Matrix.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  have ha := E.trace_mem K i
  have hb := E.trace_conn K i
  refine mul_mem_of (x := E.a i - E.β i) (current_le (fun x hx y hy => ?_) (fun x hx y hy => ?_)
    (fun x hx y hy => ?_) (fun x hx y hy => ?_) (fun x hx y hy => ?_) fun x hx y hy => ?_)
    (J_mem K hc hm i u v)
  · exact F₁_quad hb (mem_left hx) (tail_d hy)
  · exact F₁_T ha (mem_left hx) hy
  · exact F₁_quad hb (mem_left hx) (tail_curv hy)
  · exact F₁_quad hb (mem_right hx) (tail_T hy)
  · exact F₁_quad hb (mem_right hx) (tail_curv hy)
  · change (E.a i - E.β i) * (x * y) ∈ E.cls K F₁
    rw [mul_comm x]
    exact F₁_quad hb hy (tail_quad hx)

/-- The normal derivative of the temporal current as a divergence and a source. -/
theorem Vacuum.T_J_split (h : Vacuum E) : matD E.T (E.J 0) =
    ∑ l, matD (E.d l) (E.J l.succ) + E.H_J := by
  rw [h.T_J, divM, H_J]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

/-- The undifferentiated matrix has a spatial factor in every product. -/
theorem K_mem (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (u v : Fin 4) :
    E.K u v ∈ E.cls K (space * (conn * conn)) := by
  have hr {x y : B} (hx : x ∈ E.cls K (conn * conn)) (hy : y ∈ E.cls K space) :
      x * y ∈ E.cls K (space * (conn * conn)) := by
    rw [mul_comm]
    exact mem_mul hy hx
  have h2 {x : B} (hx : x ∈ E.cls K (space * (conn * conn))) :
      (2 : ℝ) • x ∈ E.cls K (space * (conn * conn)) := by
    rw [two_smul]
    exact Submodule.add_mem _ hx hx
  rw [E.K_eq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ => ?_) (Submodule.sum_mem _ fun j _ => ?_))
    ?_) (h2 (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun m _ =>
      Submodule.sum_mem _ fun l _ => ?_))) (Submodule.sum_mem _ fun i _ => ?_))
    (Submodule.sum_mem _ fun i _ => ?_)
  · exact hr (P_mem K hc hm _ _) (E.space_mem K j u v)
  · exact hr (E.square_mem K _ _) (E.space_mem K j u v)
  · rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [sq, mul_assoc]
    exact mem_mul (E.k_mem K i j) (mem_mul (E.k_conn K i j) (E.A_mem K 0 u v))
  · exact hr (mem_mul (E.k_conn K i m) (E.r_conn K i m l)) (E.space_mem K l u v)
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [← mul_assoc]
    exact hr (mem_mul (E.accel_time K i) (E.R_mem K i l)) (E.space_mem K l u v)
  · refine mul_mem_of (x := E.a i) (S := space * conn) (mul_le fun x hx y hy => ?_)
      (lie_in' (E.A_mem K 0) (E.space_mem K i) (fun x hx y hy => mem_mul hy hx) u v)
    change E.a i * (x * y) ∈ E.cls K (space * (conn * conn))
    rw [mul_left_comm]
    exact mem_mul hx (mem_mul (E.accel_time K i) hy)

variable {K} in
theorem T_prod_le {S S' : Family} : E.cls K (S * S').T ≤ E.cls K (S.T * S' + S * S'.T) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨h, rfl⟩
  change E.T (E.value S h.1 * E.value S' h.2) ∈ _
  rw [der_mul]
  exact Submodule.add_mem _ (mem_left (mem_mul (E.value_mem K S.T h.1) (E.value_mem K S' h.2)))
    (mem_right (mem_mul (E.value_mem K S h.1) (E.value_mem K S'.T h.2)))

variable {K} in
/-- A normal derivative next to a spatial and an arbitrary connection factor. -/
theorem F₁_conn_T {z : B} (hx : x ∈ E.cls K space) (hy : y ∈ E.cls K conn)
    (hz : z ∈ E.cls K conn.T) : x * (y * z) ∈ E.cls K F₁ := by
  rw [← mul_assoc]
  refine mul_mem_of (x := x * y) (T_union_le.trans (add_le (fun u hu => ?_) fun u hu => ?_)) hz
  · change x * y * u ∈ E.cls K F₁
    rw [mul_assoc]
    exact F₁_quad (mem_left hx) hy (tail_T hu)
  · change x * y * u ∈ E.cls K F₁
    rw [mul_assoc]
    exact F₁_T (mem_left hx) hy hu

/-- The normal derivative of a cubic term with a spatial factor is a source. -/
theorem T_cubic_le : E.cls K (space * (conn * conn)).T ≤ E.cls K F₁ := by
  refine T_prod_le.trans (add_le (mul_le fun x hx y hy => ?_) (mul_le fun x hx y hy => ?_))
  · rw [mul_comm]
    exact F₁_tail (mem_right hy) (tail_T hx)
  · refine mul_mem_of (x := x) (T_prod_le.trans (add_le (mul_le fun u hu v hv => ?_)
      (mul_le fun v hv u hu => F₁_conn_T hx hv hu))) hy
    change x * (u * v) ∈ E.cls K F₁
    rw [mul_comm u]
    exact F₁_conn_T hx hv hu

theorem T_K_mem [SMul ℝ K] [IsScalarTower ℝ K B] (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0)
    (u v : Fin 4) : E.T (E.K u v) ∈ E.cls K F₁ :=
  T_cubic_le K (E.real_mem K (T_mem (K_mem ℝ hc hm u v)))

end Curvature.Connection.FrameAlgebra
