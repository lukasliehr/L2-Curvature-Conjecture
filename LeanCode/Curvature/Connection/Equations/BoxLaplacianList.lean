import Curvature.Connection.Classes.TemporalCount
import Curvature.Connection.Equations.BoxLaplacian
import Curvature.Connection.Equations.ElectricPotential

/-!
# The products in the commutator of the wave operator and the leaf Laplacian

For Proposition `st:massless-baseline:box-Delta-prop`. The remainder is a real combination of the
products `𝒜²(d²f,dTf)` and `(𝒜(d𝒜,TA,Ta) + 𝒜³)(df,Tf)` with `𝒜 = (A,A₀)`. The list and its
coefficients are taken in the product of all vacuum Coulomb frames with a marked element, so they
depend neither on the frame nor on the function.
-/

noncomputable section

namespace Curvature.Connection

universe u

open Family
open Recovery (Inclusion.test)

/-- The coefficients in front of `df` and `Tf`: `𝒜(d𝒜,TA,Ta)` and `𝒜³`. -/
abbrev boxFamily : Family := conn * (conn.d + space.T + accel.T) + conn * conn * conn

/-- The products `𝒜²(d²f,dTf)` and `(𝒜(d𝒜,TA,Ta) + 𝒜³)(df,Tf)`. -/
abbrev BoxIndex : Type := (conn * conn).Index × ((Fin 3 × Fin 3) ⊕ Fin 3) ⊕
  boxFamily.Index × (Fin 3 ⊕ Unit)

namespace FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The words `d_i d_j f` and `d_i T f`. -/
def secondWord (f : B) : (Fin 3 × Fin 3) ⊕ Fin 3 → B
  | .inl p => E.d p.1 (E.d p.2 f)
  | .inr i => E.d i (E.T f)

/-- The words `d_i f` and `T f`. -/
def firstWord (f : B) : Fin 3 ⊕ Unit → B
  | .inl i => E.d i f
  | .inr _ => E.T f

/-- The products of the remainder. -/
def boxTerm (f : B) : BoxIndex → B
  | .inl h => E.value (conn * conn) h.1 * E.secondWord f h.2
  | .inr h => E.value boxFamily h.1 * E.firstWord f h.2

/-- The real combinations of the products of the remainder. -/
def boxClass (f : B) : Submodule ℝ B := Submodule.span ℝ (Set.range (E.boxTerm f))

section Membership

variable {E} {f x : B}

private theorem mul_word {S : Family} {w : B} {N : Submodule ℝ B} (h : ∀ i, E.value S i * w ∈ N)
    (hx : x ∈ E.cls ℝ S) : x * w ∈ N := by
  have hs : E.cls ℝ S ≤ N.comap (LinearMap.mulRight ℝ w) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact h i
  exact hs hx

theorem second_mem (hx : x ∈ E.cls ℝ (conn * conn)) (w : (Fin 3 × Fin 3) ⊕ Fin 3) :
    x * E.secondWord f w ∈ E.boxClass f :=
  mul_word (fun i => Submodule.subset_span ⟨.inl (i,w),rfl⟩) hx

theorem first_mem (hx : x ∈ E.cls ℝ boxFamily) (w : Fin 3 ⊕ Unit) :
    x * E.firstWord f w ∈ E.boxClass f :=
  mul_word (fun i => Submodule.subset_span ⟨.inr (i,w),rfl⟩) hx

private theorem dd_mem (hx : x ∈ E.cls ℝ (conn * conn)) (i j : Fin 3) :
    x * E.d i (E.d j f) ∈ E.boxClass f := second_mem hx (.inl (i,j))
private theorem dT_mem (hx : x ∈ E.cls ℝ (conn * conn)) (i : Fin 3) :
    x * E.d i (E.T f) ∈ E.boxClass f := second_mem hx (.inr i)
private theorem df_mem (hx : x ∈ E.cls ℝ boxFamily) (i : Fin 3) :
    x * E.d i f ∈ E.boxClass f := first_mem hx (.inl i)
private theorem Tf_mem (hx : x ∈ E.cls ℝ boxFamily) : x * E.T f ∈ E.boxClass f :=
  first_mem hx (.inr ())

end Membership

/-! ### The coefficients -/

theorem evolutionRest_mem (i j : Fin 3) : E.evolutionRest i j ∈ E.cls ℝ (conn * conn) :=
  sub_mem (add_mem (add_mem (neg_mem (mem_mul (E.accel_time ℝ i) (E.accel_time ℝ j)))
    (sum_mem fun l _ => mem_mul (E.r_conn ℝ i l j) (E.accel_time ℝ l)))
    (sum_mem fun l _ => mem_mul (E.R_mem ℝ i l) (E.k_conn ℝ l j)))
    (sum_mem fun l _ => mem_mul (E.q_conn ℝ j l) (E.k_conn ℝ i l))

private theorem twice_mem {N : Submodule ℝ B} {x : B} (h : x ∈ N) : 2 * x ∈ N := by
  rw [two_mul]
  exact add_mem h h

theorem commCoeff_mem (p : Fin 3) : E.commCoeff p ∈ E.cls ℝ (space * (space + accel)) :=
  sub_mem (twice_mem (sum_mem fun i _ => mem_mul (E.k_mem ℝ i p) (mem_right (E.accel_mem ℝ i))))
    (twice_mem (sum_mem fun i _ => sum_mem fun j _ =>
      mem_mul (E.k_mem ℝ i j) (mem_left (E.r_mem ℝ i p j))))

theorem T_commCoeff_mem (p : Fin 3) : E.T (E.commCoeff p) ∈ E.cls ℝ boxFamily :=
  E.cls_into (T_prod (E.commCoeff_mem p))

theorem T_kk_mem : E.T E.kk ∈ E.cls ℝ boxFamily := by
  refine E.cls_into (T_prod (S := space) (S' := space) (sum_mem fun i _ => sum_mem fun j _ => ?_))
  rw [sq]
  exact mem_mul (E.k_mem ℝ i j) (E.k_mem ℝ i j)

variable {E} in
theorem lap_acceleration_mem (h : Vacuum E) (hc : E.Coulomb) (m : Fin 3) :
    E.lap (E.a m) ∈ E.cls ℝ boxFamily := by
  obtain ⟨L,_,hL⟩ := temporal_count h hc m.succ 0
  change E.lap (E.A 0 m.succ 0) ∈ _
  rw [← hL]
  exact E.cls_into (E.signed_mem L)

/-! ### The remainder -/

private theorem cubic_mem {x y : B} (hx : x ∈ E.cls ℝ (conn * conn)) (hy : y ∈ E.cls ℝ conn) :
    x * y ∈ E.cls ℝ boxFamily := mem_right (mem_mul hx hy)

private theorem derived_mem {x y : B} (hx : x ∈ E.cls ℝ conn) (hy : y ∈ E.cls ℝ conn.d) :
    x * y ∈ E.cls ℝ boxFamily := mem_left (mem_mul hx (mem_left (mem_left hy)))

private theorem shift_first (i : Fin 3) (f : B) {x : B} (hx : x ∈ E.cls ℝ (conn * conn)) :
    x * E.shift i f ∈ E.boxClass f := by
  have h : x * E.shift i f = x * E.a i * E.T f + ∑ p, x * E.R i p * E.d p f := by
    rw [shift,mul_add,Finset.mul_sum,mul_assoc]
    simp only [mul_assoc]
  rw [h]
  exact add_mem (Tf_mem (E.cubic_mem hx (E.accel_time ℝ i)))
    (sum_mem fun p _ => df_mem (E.cubic_mem hx (E.R_mem ℝ i p)) p)

private theorem shift_words (i j : Fin 3) (f : B) :
    E.k i j * (E.d i (E.shift j f) + E.shift i (E.d j f)) ∈ E.boxClass f := by
  have h : E.k i j * (E.d i (E.shift j f) + E.shift i (E.d j f)) =
      E.k i j * E.d i (E.a j) * E.T f + E.k i j * E.a j * E.d i (E.T f) +
        ∑ p, E.k i j * E.d i (E.R j p) * E.d p f + ∑ p, E.k i j * E.R j p * E.d i (E.d p f) +
        E.k i j * E.a i * E.d j (E.T f) + E.k i j * E.a i * E.shift j f +
        ∑ p, E.k i j * E.R i p * E.d p (E.d j f) := by
    have h₁ : E.shift i (E.d j f) = E.a i * (E.d j (E.T f) + E.shift j f) +
        ∑ p, E.R i p * E.d p (E.d j f) := by rw [← E.T_d]; rfl
    have h₂ : E.d i (E.shift j f) = E.d i (E.a j) * E.T f + E.a j * E.d i (E.T f) +
        ∑ p, (E.d i (E.R j p) * E.d p f + E.R j p * E.d i (E.d p f)) := by
      rw [shift,map_add,map_sum,der_mul]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun p _ => der_mul _ _ _)
    rw [h₁,h₂]
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    ring
  have hk := E.k_conn ℝ i j
  rw [h]
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact Tf_mem (E.derived_mem hk (d_mem i (E.accel_time ℝ j)))
  · exact dT_mem (mem_mul hk (E.accel_time ℝ j)) i
  · exact sum_mem fun p _ => df_mem (E.derived_mem hk (d_mem i (E.R_mem ℝ j p))) p
  · exact sum_mem fun p _ => dd_mem (mem_mul hk (E.R_mem ℝ j p)) i p
  · exact dT_mem (mem_mul hk (E.accel_time ℝ i)) j
  · exact E.shift_first j f (mem_mul hk (E.accel_time ℝ i))
  · exact sum_mem fun p _ => dd_mem (mem_mul hk (E.R_mem ℝ i p)) p j

private theorem leaf_words (m : Fin 3) (f : B) : E.a m * E.H_S f m ∈ E.boxClass f := by
  have h : E.a m * E.H_S f m = ∑ j, ∑ l, E.a m * E.d j (E.br j m l) * E.d l f +
      ∑ j, ∑ l, (E.a m * E.br j m l * E.d j (E.d l f) + E.a m * E.br j m l * E.d l (E.d j f)) +
      ∑ l, E.a m * E.d m (E.β l) * E.d l f -
      ∑ j, ∑ l, E.a m * E.β j * E.br j m l * E.d l f := by
    simp only [H_S,mul_add,mul_sub,Finset.mul_sum,mul_assoc]
  have ha := E.accel_time ℝ m
  have hb (j l : Fin 3) : E.br j m l ∈ E.cls ℝ conn := mem_left (E.br_mem ℝ j m l)
  rw [h]
  refine sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact sum_mem fun j _ => sum_mem fun l _ => df_mem (E.derived_mem ha (d_mem j (hb j l))) l
  · exact sum_mem fun j _ => sum_mem fun l _ => add_mem (dd_mem (mem_mul ha (hb j l)) j l)
      (dd_mem (mem_mul ha (hb j l)) l j)
  · exact sum_mem fun l _ => df_mem (E.derived_mem ha (d_mem m (E.β_conn ℝ l))) l
  · exact sum_mem fun j _ => sum_mem fun l _ =>
      df_mem (E.cubic_mem (mem_mul ha (E.β_conn ℝ j)) (hb j l)) l

variable {E} in
/-- The remainder is a real combination of the products of the statement. -/
theorem boxRest_mem (h : Vacuum E) (hc : E.Coulomb) (f : B) : E.boxRest f ∈ E.boxClass f := by
  have hW (p : Fin 3) : E.commCoeff p ∈ E.cls ℝ (conn * conn) := E.cls_into (E.commCoeff_mem p)
  have ha (i : Fin 3) : E.a i * ∑ p, E.R i p * E.d p (E.T f) =
      ∑ p, E.a i * E.R i p * E.d p (E.T f) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
  rw [boxRest]
  refine sub_mem (sub_mem (sub_mem (sub_mem (sub_mem (sub_mem (sub_mem (sub_mem
    (neg_mem (twice_mem ?_)) (twice_mem ?_)) (twice_mem ?_)) ?_) (twice_mem ?_)) ?_) ?_) ?_) ?_
  · exact sum_mem fun i _ => sum_mem fun j _ => dd_mem (E.evolutionRest_mem i j) i j
  · exact sum_mem fun i _ => sum_mem fun j _ => E.shift_words i j f
  · refine sum_mem fun i _ => ?_
    rw [ha]
    exact sum_mem fun p _ => dT_mem (mem_mul (E.accel_time ℝ i) (E.R_mem ℝ i p)) p
  · exact Tf_mem E.T_kk_mem
  · exact sum_mem fun p _ => dT_mem (hW p) p
  · exact sum_mem fun p _ => df_mem (E.T_commCoeff_mem p) p
  · exact sum_mem fun p _ => E.shift_first p f (hW p)
  · exact sum_mem fun m _ => E.leaf_words m f
  · exact sum_mem fun m _ => df_mem (lap_acceleration_mem h hc m) m

end FrameAlgebra

end Curvature.Connection
