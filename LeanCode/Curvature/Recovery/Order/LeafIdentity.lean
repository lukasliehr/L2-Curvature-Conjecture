import Curvature.Connection.Equations.Commutator
import Curvature.Connection.Words.Commutator

/-!
# The spatial source in the algebra of a leaf

The algebraic part of `st:a25-spatial-recovery:identity`. On a leaf the bracket of the frame and
the contraction of two alternating symbols give `curl curl a = ∑ e_j e_i a_j - ∑ e_j e_j a_i`.
Hence the leading terms of `Δ(a - curl b)` cancel when `-Δb = curl a`. For the connection, Cartan's
equation identifies `e_j A_i - e_i A_j`, and the Coulomb condition with the vacuum momentum equation
gives the entries of `∑ e_j A_j`.
-/

open Matrix
noncomputable section

namespace Curvature.Recovery.SpatialSource

open Connection (FrameAlgebra matD matD_apply)
open Connection.Words (LeafAlgebra)
open WeylArray (epsilon)

variable {B : Type*} [CommRing B] [Algebra ℝ B]

section Leaf

variable (G : LeafAlgebra B)

/-- The Laplacian as a linear map. -/
def lapLinear : B →ₗ[ℝ] B := ∑ l, ((G.e l : B →ₗ[ℝ] B) ∘ₗ (G.e l : B →ₗ[ℝ] B) -
  LinearMap.mulLeft ℝ (G.β l) ∘ₗ (G.e l : B →ₗ[ℝ] B))

theorem lap_linear (f : B) : G.lap f = lapLinear G f := by
  rw [lapLinear,LinearMap.sum_apply]
  rfl

/-- The curl of a triple. -/
def leafCurl (a : Fin 3 → B) (l : Fin 3) : B := ∑ p, ∑ q, epsilon l p q • G.e p (a q)

theorem curl_curl (a : Fin 3 → B) (i : Fin 3) : leafCurl G (leafCurl G a) i =
    ∑ j, G.e j (G.e i (a j)) - ∑ j, G.e j (G.e j (a i)) := by
  fin_cases i <;> simp [leafCurl,Fin.sum_univ_three,epsilon,barL,barR] <;> abel

/-- The bracket exchanges the two derivatives. -/
theorem exchange_sum (a : Fin 3 → B) (i : Fin 3) : ∑ j, G.e j (G.e i (a j)) =
    G.e i (∑ j, G.e j (a j)) + ∑ j, ∑ h, G.c j i h * G.e h (a j) := by
  rw [map_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => G.exchange j i (a j)

/-- The Laplacian of a triple in terms of its antisymmetric derivative. -/
theorem lap_first (a : Fin 3 → B) (i : Fin 3) : G.lap (a i) =
    ∑ j, G.e j (G.e j (a i) - G.e i (a j)) + G.e i (∑ j, G.e j (a j)) +
      ∑ j, ∑ h, G.c j i h * G.e h (a j) - ∑ j, G.β j * G.e j (a i) := by
  simp only [LeafAlgebra.lap,map_sub,Finset.sum_sub_distrib]
  rw [exchange_sum]
  ring

/-- The Laplacian of `a - curl b` when `-Δb = curl a`. -/
theorem lap_remainder {a b : Fin 3 → B} (h : ∀ l, G.lap (b l) = -leafCurl G a l) (i : Fin 3) :
    G.lap (a i - leafCurl G b i) = G.e i (∑ j, G.e j (a j)) +
      ∑ j, ∑ h, G.c j i h * G.e h (a j) - ∑ j, G.β j * G.e j (a i) -
        ∑ p, ∑ l, epsilon i p l • (G.lap (G.e p (b l)) - G.e p (G.lap (b l))) := by
  have h₁ : G.lap (leafCurl G b i) =
      ∑ p, ∑ l, epsilon i p l • (G.lap (G.e p (b l)) - G.e p (G.lap (b l))) -
        leafCurl G (leafCurl G a) i := by
    have h₂ : leafCurl G (leafCurl G a) i = -∑ p, ∑ l, epsilon i p l • G.e p (G.lap (b l)) := by
      rw [← Finset.sum_neg_distrib,leafCurl]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h,map_neg,smul_neg,neg_neg]
    rw [h₂,lap_linear,leafCurl]
    simp only [map_sum,map_smul,← lap_linear,smul_sub,Finset.sum_sub_distrib]
    abel
  rw [lap_linear,map_sub,← lap_linear,← lap_linear,h₁,curl_curl,exchange_sum]
  simp only [LeafAlgebra.lap,Finset.sum_sub_distrib]
  ring

end Leaf

section Frame

variable (E : FrameAlgebra B)

/-- The bracket coefficient `c_ji^h = r_j^h_i - r_i^h_j`. -/
def coefficient (j i h : Fin 3) : B := E.r j h i - E.r i h j

/-- The trace `𝒟 = ∑ e_j A_j`. -/
def trace : Matrix (Fin 4) (Fin 4) B := ∑ j : Fin 3, matD (E.d j) (E.A j.succ)

/-- The tensor `H_ji = F_ji + c_ji^h A_h - [A_j,A_i]`. -/
def curlForm (j i : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  E.F j.succ i.succ + ∑ h, coefficient E j i h • E.A h.succ - ⁅E.A j.succ,E.A i.succ⁆

/-- Cartan's equation in spatial directions. -/
theorem curlForm_eq (j i : Fin 3) :
    curlForm E j i = matD (E.d j) (E.A i.succ) - matD (E.d i) (E.A j.succ) := by
  have h₀ : E.A j.succ 0 i.succ - E.A i.succ 0 j.succ = 0 := by
    rw [E.entry_k',E.entry_k',E.k_symm,sub_self]
  rw [curlForm,FrameAlgebra.F,Connection.cartanForm,Fin.sum_univ_succ,h₀,zero_smul,zero_add]
  change matD (E.d j) (E.A i.succ) - matD (E.d i) (E.A j.succ) -
    ∑ h, coefficient E j i h • E.A h.succ + ⁅E.A j.succ,E.A i.succ⁆ + _ - _ = _
  abel

theorem trace_apply (u v : Fin 4) :
    trace E u v = E.S u v + ∑ j, E.β j * E.A j.succ u v := by
  rw [E.S_apply,FrameAlgebra.div,trace,Matrix.sum_apply]
  simp only [matD_apply]
  ring

theorem trace_space (h : E.Coulomb) (a b : Fin 3) :
    trace E a.succ b.succ = ∑ j, E.β j * E.r j a b := by
  rw [trace_apply,h,zero_add]
  rfl

theorem trace_boost (h : ∀ l, E.momentum l = 0) (b : Fin 3) :
    trace E 0 b.succ = -(∑ j, E.β j * E.k j b) - ∑ j, ∑ i, E.r j i b * E.k j i ∧
      trace E b.succ 0 = -(∑ j, E.β j * E.k j b) - ∑ j, ∑ i, E.r j i b * E.k j i := by
  constructor
  · rw [trace_apply,E.S_boost,h]
    simp only [E.entry_k',mul_neg,Finset.sum_neg_distrib]
    ring
  · rw [trace_apply,E.S_symm,E.S_boost,h]
    simp only [E.entry_k,mul_neg,Finset.sum_neg_distrib]
    ring

theorem trace_zero : trace E 0 0 = 0 := by
  rw [trace_apply,E.S_zero,zero_add]
  exact Finset.sum_eq_zero fun j _ => by rw [E.entry_00,mul_zero]

/-- The first-order coefficient `Q_p^h` of the commutator of the Laplacian with `e_p`. -/
def firstEntry (p h : Fin 3) : B := ∑ j, E.d j (E.r j h p) -
  ∑ j : Fin 3, E.F j.succ p.succ h.succ j.succ - ∑ j, ∑ v, coefficient E j p v * E.r v h j +
    ∑ j : Fin 3, ⁅E.A j.succ,E.A p.succ⁆ h.succ j.succ + ∑ j, E.β j * coefficient E p j h

theorem firstEntry_eq (p h : Fin 3) : ∑ j, E.d j (coefficient E j p h) + E.d p (E.β h) +
    ∑ j, E.β j * coefficient E p j h = firstEntry E p h := by
  have hF (j : Fin 3) : E.F j.succ p.succ h.succ j.succ = E.d j (E.r p h j) - E.d p (E.r j h j) -
      ∑ v, coefficient E j p v * E.r v h j + ⁅E.A j.succ,E.A p.succ⁆ h.succ j.succ := by
    have he := congrArg (fun U : Matrix (Fin 4) (Fin 4) B => U h.succ j.succ) (curlForm_eq E j p)
    simp only [curlForm,Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,matD_apply] at he
    change _ + ∑ v, coefficient E j p v * E.r v h j - _ =
      E.d j (E.r p h j) - E.d p (E.r j h j) at he
    linear_combination he
  simp only [firstEntry,hF,coefficient,map_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    FrameAlgebra.β,map_sum]
  ring

end Frame

end Curvature.Recovery.SpatialSource
