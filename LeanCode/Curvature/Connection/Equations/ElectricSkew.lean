import Curvature.Connection.Classes.Calculus
import Curvature.Connection.Equations.Lapse
import Curvature.Recovery.Lists.Cartan

/-!
# A skew spatial potential for the electric curvature

Lemma `st:massless-baseline:electric-skew` in a frame algebra. The Ricci entry of two spatial
directions gives `E_ab = ∑ (F_pb)^p_a`, and Cartan's formula turns this into spatial derivatives of
the connection and the quadratic rest. The temporal Ricci entry says that `E` has no trace. Moving
half of the traced equation into the potential makes it skew in its first two indices, so that a
second divergence only sees the frame brackets.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

open Family
open Recovery (Inclusion.sound Inclusion.test bracketCoeff spaceRest space_cartan)

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- `U_{apb} = (A_b)^p_a + δ_pb β_a - δ_ab β_p`. -/
def skewU (a p b : Fin 3) : B :=
  E.r b p a + (if p = b then E.β a else 0) - if a = b then E.β p else 0

/-- `Q_ab = ∑_p ([A_p,A_b] - ∑_l C_pb^l A_l)^p_a` with the full matrix product. -/
def electricQ (a b : Fin 3) : B := ∑ p : Fin 3, spaceRest E p b p.succ a.succ

/-- `D_ab = Q_ab - ½ δ_ab ∑_i Q_ii`. -/
def electricD (a b : Fin 3) : B :=
  E.electricQ a b - if a = b then (1/2:ℝ) • ∑ i, E.electricQ i i else 0

theorem skewU_skew (a p b : Fin 3) : E.skewU a p b = -E.skewU p a b := by
  rw [skewU,skewU,E.r_skew b p a]
  ring

/-- The class of a smaller family. -/
theorem cls_into {S S' : Family} {x : B} (h : x ∈ E.cls ℝ S)
    (hS : Inclusion.test 40 S S' = true := by rfl) : x ∈ E.cls ℝ S' :=
  Submodule.span_mono (Inclusion.sound E 40 S S' hS) h

/-- The product rule for a class of products. -/
theorem d_prod {S S' : Family} {x : B} (h : x ∈ E.cls ℝ (S * S')) (i : Fin 3) :
    E.d i x ∈ E.cls ℝ (S.d * S' + S * S'.d) := by
  have hm := Submodule.mem_map_of_mem (f := (E.d i : B →ₗ[ℝ] B)) h
  rw [cls,Submodule.map_span] at hm
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  change E.d i (E.value S j.1 * E.value S' j.2) ∈ _
  rw [der_mul]
  exact add_mem (mem_left (mem_mul (E.value_mem ℝ S.d (i,j.1)) (E.value_mem ℝ S' j.2)))
    (mem_right (mem_mul (E.value_mem ℝ S j.1) (E.value_mem ℝ S'.d (i,j.2))))

theorem bracketCoeff_mem (s u p : Fin 3) : bracketCoeff E s u p ∈ E.cls ℝ space :=
  sub_mem (E.r_mem ℝ s p u) (E.r_mem ℝ u p s)

theorem spaceRest_mem (s u : Fin 3) (α γ : Fin 4) :
    spaceRest E s u α γ ∈ E.cls ℝ (space * space) := by
  rw [spaceRest,Matrix.add_apply,Matrix.neg_apply,Matrix.sum_apply]
  exact add_mem (neg_mem (sum_mem fun p _ => mem_mul (E.bracketCoeff_mem s u p)
    (E.space_mem ℝ p α γ))) (mem_lie (E.space_mem ℝ s) (E.space_mem ℝ u) α γ)

theorem skewU_mem (a p b : Fin 3) : E.skewU a p b ∈ E.cls ℝ space := by
  refine sub_mem (add_mem (E.r_mem ℝ b p a) ?_) ?_ <;> split_ifs
  exacts [E.β_mem ℝ a,zero_mem _,E.β_mem ℝ p,zero_mem _]

theorem electricQ_mem (a b : Fin 3) : E.electricQ a b ∈ E.cls ℝ (space * space) :=
  sum_mem fun p _ => E.spaceRest_mem p b _ _

theorem electricD_mem (a b : Fin 3) : E.electricD a b ∈ E.cls ℝ (space * space) := by
  refine sub_mem (E.electricQ_mem a b) ?_
  split_ifs
  exacts [Submodule.smul_mem _ _ (sum_mem fun i _ => E.electricQ_mem i i),zero_mem _]

variable {E} (h : Vacuum E)
include h

/-- The electric curvature is the spatial trace of the curvature. -/
theorem el_spatial (a b : Fin 3) : E.el a b = ∑ p : Fin 3, E.F p.succ b.succ p.succ a.succ := by
  have hr := h.ricci b.succ a.succ
  have hs := E.F_raise_skew 0 b.succ 0 a.succ
  rw [sign_succ,sign_zero,one_smul,neg_one_smul,neg_neg,E.F_skew 0 b.succ] at hs
  rw [Fin.sum_univ_succ,E.F_skew 0 b.succ,hs] at hr
  rw [Matrix.neg_apply] at hr
  change E.F b.succ 0 a.succ 0 = _
  linear_combination -hr

theorem el_trace : ∑ i, E.el i i = 0 := by
  have hr := h.ricci 0 0
  rwa [Fin.sum_univ_succ,E.F_self,Matrix.zero_apply,zero_add] at hr

/-- Cartan's formula for the trace. -/
theorem el_cartan (a b : Fin 3) :
    E.el a b = ∑ p, E.d p (E.r b p a) + E.d b (E.β a) + E.electricQ a b := by
  have hβ : ∑ p, E.r p p a = -E.β a := by
    rw [β,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => E.r_skew p p a
  have hd : ∑ p, E.d b (E.r p p a) = -E.d b (E.β a) := by rw [← map_sum,hβ,map_neg]
  rw [el_spatial h]
  simp only [space_cartan,Matrix.add_apply,Matrix.sub_apply,matD_apply,E.entry_r,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,hd,electricQ]
  ring

theorem beta_divergence : 2 * ∑ p, E.d p (E.β p) + ∑ i, E.electricQ i i = 0 := by
  have ht := el_trace h
  have hs : ∑ a, ∑ p, E.d p (E.r a p a) = ∑ p, E.d p (E.β p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => (map_sum _ _ _).symm
  simp only [el_cartan h,Finset.sum_add_distrib,hs] at ht
  linear_combination ht

/-- The electric curvature is the divergence of a skew potential up to a quadratic term. -/
theorem el_skew (a b : Fin 3) :
    E.el a b = ∑ p, E.d p (E.skewU a p b) + E.electricD a b := by
  have hb := beta_divergence h
  have h₁ : ∑ p, E.d p (if p = b then E.β a else 0) = E.d b (E.β a) := by
    rw [Finset.sum_eq_single b (fun p _ hp => by rw [if_neg hp,map_zero])
      (fun hb => absurd (Finset.mem_univ b) hb),if_pos rfl]
  rw [el_cartan h]
  simp only [skewU,electricD,map_add,map_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,h₁]
  split_ifs with hab
  · have hh : (1/2:ℝ) • (2 * ∑ p, E.d p (E.β p) + ∑ i, E.electricQ i i) = 0 := by rw [hb,smul_zero]
    have h₂ : (1/2:ℝ) • (2 * ∑ p, E.d p (E.β p)) = ∑ p, E.d p (E.β p) := by
      rw [two_mul,smul_add,← add_smul]
      norm_num
    rw [smul_add,h₂] at hh
    linear_combination hh
  · simp only [map_zero,Finset.sum_const_zero]
    ring

/-- The divergence of the electric curvature has no second derivatives of the connection. -/
theorem div_el (b : Fin 3) : ∑ a, E.d a (E.el a b) =
    (1/2:ℝ) • ∑ a, ∑ p, ∑ l, bracketCoeff E a p l * E.d l (E.skewU a p b) +
      ∑ a, E.d a (E.electricD a b) := by
  have hs : ∑ a, ∑ p, E.d a (E.d p (E.skewU a p b)) =
      -∑ a, ∑ p, E.d a (E.d p (E.skewU a p b)) +
        ∑ a, ∑ p, ∑ l, bracketCoeff E a p l * E.d l (E.skewU a p b) := by
    have hc : ∑ a, ∑ p, E.d p (E.d a (E.skewU a p b)) =
        -∑ a, ∑ p, E.d a (E.d p (E.skewU a p b)) := by
      rw [Finset.sum_comm,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [E.skewU_skew p a b,map_neg,map_neg]
    rw [← hc]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => E.space_space a p _
  have hd : ∑ a, ∑ p, E.d a (E.d p (E.skewU a p b)) =
      (1/2:ℝ) • ∑ a, ∑ p, ∑ l, bracketCoeff E a p l * E.d l (E.skewU a p b) := by
    rw [eq_neg_add_iff_add_eq] at hs
    rw [← hs,← two_smul ℝ,smul_smul]
    norm_num
  rw [← hd,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [el_skew h,map_add,map_sum]

/-- The divergence of the electric curvature is a real combination of products `A dA`. -/
theorem div_el_mem (b : Fin 3) : ∑ a, E.d a (E.el a b) ∈ E.cls ℝ (space * space.d) := by
  rw [div_el h]
  exact add_mem (Submodule.smul_mem _ _ (sum_mem fun a _ => sum_mem fun p _ => sum_mem fun l _ =>
    mem_mul (E.bracketCoeff_mem a p l) (d_mem l (E.skewU_mem a p b))))
    (sum_mem fun a _ => E.cls_into (E.d_prod (E.electricD_mem a b) a))

end Curvature.Connection.FrameAlgebra
