import Curvature.Geometry.Current.Algebra
import Curvature.Optical.FixedFace.Current.Frame

/-!
# The divergence estimate for the current in a frame

For `st:fd109-1:cutoff-flux` and `st:fd109-1:cylinder-energy`, the estimate of
`st:ordinary:current` in arrays. The base frame has the coefficients `w` of the metric and the
bundle frame has arbitrary smooth skew coefficients `θ`, so `Q = θ-w` is the derivative of the
isometry matching the frames. Skewness removes all connection terms from the divergence, and the
algebra of the ordinary current gives the rest.
-/

open Filter Module Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.FixedFace

open Chart (Form)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Definitions

variable (h : E → Form E) (D : Set E) (e : Fin 3 → E → E) (θ : Fin 3 → Fin 3 → Fin 3 → E → ℝ)
  (f : Fin 3 → Fin 3 → E → ℝ)

/-- The covariant derivative `((∇_{e_i} F) u_j)^a` of the array `(F u_j)^a = f j a`. -/
def firstArray (i j a : Fin 3) (z : E) : ℝ :=
  along D e (f j a) i z - (∑ l, θ i l j z * f l a z) - ∑ l, θ i l a z * f j l z

/-- The components `J_F(e_i)` of the current. -/
def currentArray (i : Fin 3) (z : E) : ℝ :=
  ∑ j, ∑ a, (f j a z * firstArray D e θ f j i a z - f i a z * firstArray D e θ f j j a z)

/-- The curvature of the bundle coefficients in the base frame. -/
def curvatureArray (i j l k : Fin 3) (z : E) : ℝ :=
  along D e (θ j l k) i z - along D e (θ i l k) j z +
    (∑ m, (θ i l m z * θ j m k z - θ j l m z * θ i m k z)) -
      ∑ m, (conn h D e i m j z - conn h D e j m i z) * θ m l k z

end Definitions

namespace Arrays

variable (θ w : Fin 3 → Fin 3 → Fin 3 → ℝ) (f : Fin 3 → Fin 3 → ℝ)
  (df : Fin 3 → Fin 3 → Fin 3 → ℝ) (dd dθ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)

def P (i j a : Fin 3) : ℝ := df i j a - (∑ l, θ i l j * f l a) - ∑ l, θ i l a * f j l

def dP (i j k a : Fin 3) : ℝ := dd i j k a -
  (∑ l, (dθ i j l k * f l a + θ j l k * df i l a)) -
    ∑ l, (dθ i j l a * f k l + θ j l a * df i k l)

def H (i j k a : Fin 3) : ℝ := dP θ f df dd dθ i j k a - (∑ l, w i l j * P θ f df l k a) -
  (∑ l, θ i l k * P θ f df j l a) - ∑ l, θ i l a * P θ f df j k l

def Ω (i j l k : Fin 3) : ℝ := dθ i j l k - dθ j i l k +
  (∑ m, (θ i l m * θ j m k - θ j l m * θ i m k)) - ∑ m, (w i m j - w j m i) * θ m l k

variable {θ w f df dd dθ}

theorem Ω_skew (hθ : ∀ i l j, θ i l j = -θ i j l) (hd : ∀ i j l k, dθ i j l k = -dθ i j k l)
    (i j l k : Fin 3) : Ω θ w dθ i j l k = -Ω θ w dθ i j k l := by
  have h₁ : ∑ m, (θ i l m * θ j m k - θ j l m * θ i m k) =
      -∑ m, (θ i k m * θ j m l - θ j k m * θ i m l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hθ i l m,hθ j m k,hθ j l m,hθ i m k]
    ring
  have h₂ : ∑ m, (w i m j - w j m i) * θ m l k = -∑ m, (w i m j - w j m i) * θ m k l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [hθ m l k,mul_neg]
  rw [Ω,Ω,h₁,h₂,hd i j l k,hd j i l k]
  ring

/-- The commutator of the second covariant derivatives is the curvature. -/
theorem commutator (i j k a : Fin 3)
    (hd : dd i j k a - dd j i k a = ∑ l, (w i l j - w j l i) * df l k a) :
    H θ w f df dd dθ i j k a - H θ w f df dd dθ j i k a =
      -(∑ l, Ω θ w dθ i j l a * f k l) - ∑ l, Ω θ w dθ i j l k * f l a := by
  simp only [H,dP,P,Ω,Fin.sum_univ_three] at hd ⊢
  linear_combination hd

/-- Skewness removes the coefficients from the derivative of one component of the current. -/
theorem component {S Θ : Fin 3 → Fin 3 → ℝ} (hS : ∀ l j, S l j = -S j l)
    (hΘ : ∀ l j, Θ l j = -Θ j l) (m : Fin 3) (u v : Fin 3 → Fin 3 → ℝ)
    (p q : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ j, ∑ a, (v j a * p j m a + u j a * q j m a - (v m a * p j j a + u m a * q j j a)) =
      (∑ j, ∑ a, ((v j a - (∑ l, S l j * u l a) - ∑ l, Θ l a * u j l) * p j m a +
        u j a * (q j m a - (∑ l, S l j * p l m a) - (∑ l, S l m * p j l a) -
          ∑ l, Θ l a * p j m l) -
        ((v m a - (∑ l, S l m * u l a) - ∑ l, Θ l a * u m l) * p j j a +
        u m a * (q j j a - (∑ l, S l j * p l j a) - (∑ l, S l j * p j l a) -
          ∑ l, Θ l a * p j j l)))) +
      ∑ l, S l m * ∑ j, ∑ a, (u j a * p j l a - u l a * p j j a) := by
  have hs (l) : S l l = 0 := by linarith only [hS l l]
  have ht (l) : Θ l l = 0 := by linarith only [hΘ l l]
  simp only [Fin.sum_univ_three,hs 0,hs 1,hs 2,ht 0,ht 1,ht 2,hS 1 0,hS 2 0,hS 2 1,hΘ 1 0,hΘ 2 0,
    hΘ 2 1]
  ring

end Arrays

end Curvature.Optical.FixedFace
