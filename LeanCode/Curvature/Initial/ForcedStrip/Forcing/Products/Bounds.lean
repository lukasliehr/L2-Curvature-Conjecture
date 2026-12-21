import Curvature.Initial.ForcedStrip.Forcing.Products.Identity

/-!
# Scalar and contraction estimates for the strong terms of NP

Lemma 49.16 (`st:initial-angular:r-forcing`). Every derivative of
a trace costs only the dimension factor. The rate estimate keeps
the last argument free so k(N,R) uses the velocity remainder.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace Products

theorem frame_length {G : Mat 3} (hp : G.PosDef) (i : Fin 3) : length G (frame G i) = 1 := by
  rw [length,frame,Continuity.frame_pairing hp,real_inner_self_eq_norm_sq]
  simp [Sobolev.axis]

theorem tr_le {G : Mat 3} (hp : G.PosDef) (A : Two) : |tr G A| ≤ 3 * Norms.length G A := by
  unfold tr
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have h (i : Fin 3) : |covTwo A (frame G i) (frame G i)| ≤ Norms.length G A := by
    simpa only [frame_length hp,mul_one] using covTwo_le hp A (frame G i) (frame G i)
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

theorem pair_le {G : Mat 3} (hp : G.PosDef) (A B : Two) :
    |pair G A B| ≤ 3 * (Norms.length G A * Norms.length G B) := by
  unfold pair
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have h (i : Fin 3) :
      |covTwo A (frame G i) (sharp G B (frame G i))| ≤ Norms.length G A * Norms.length G B := by
    have hu := sharp_le hp B (frame G i)
    have hv := covTwo_le hp A (frame G i) (sharp G B (frame G i))
    rw [frame_length hp,mul_one] at hu hv
    exact hv.trans (mul_le_mul_of_nonneg_left hu (Norms.length_nonneg _ _))
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

include H

theorem normal_tensor_le (hx : x ∈ F.S w) (A : Ambient → Two) :
    Norms.length (g x) (F.tensorN g w A x) ≤ F.tensorDLength g w A x := by
  have hh := FirstNormal.tensor_direction_le H w A x (F.N g w x)
  rwa [normal_length H hx,mul_one] at hh

theorem normal_tr_le (hx : x ∈ F.S w) (A : Ambient → Two) :
    |tr (g x) (F.tensorN g w A x)| ≤ 3 * F.tensorDLength g w A x :=
  (tr_le (H.ambient.data.positive x) _).trans
    (mul_le_mul_of_nonneg_left (normal_tensor_le H hx A) (by norm_num))

theorem normal_pair_le (hx : x ∈ F.S w) (A B : Ambient → Two) :
    |pair (g x) (F.tensorN g w A x) (B x) + pair (g x) (A x) (F.tensorN g w B x)| ≤
      3 * (F.tensorDLength g w A x * magnitude g B x) +
        3 * (magnitude g A x * F.tensorDLength g w B x) := by
  have hp := H.ambient.data.positive x
  exact (abs_add_le ..).trans (add_le_add
    ((pair_le hp _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (normal_tensor_le H hx A) (Norms.length_nonneg _ _)) (by norm_num)))
    ((pair_le hp _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (normal_tensor_le H hx B) (Norms.length_nonneg _ _)) (by norm_num))))

theorem rate_le (hx : x ∈ F.S w) (A : Ambient → Two) (Y Z : Ambient → Ambient) (V : Ambient) :
    |rate F g w A Y Z x V| ≤
      F.tensorDLength g w A x * vectorSize g Y x * vectorSize g Z x +
      magnitude g A x * vectorSize g (F.vectorN g w Y) x * vectorSize g Z x +
      magnitude g A x * vectorSize g Y x * length (g x) V := by
  have hp := H.ambient.data.positive x
  unfold rate
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ?_ (covTwo_le hp _ _ _))) (covTwo_le hp _ _ _))
  exact (covTwo_le hp _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (normal_tensor_le H hx A) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

omit H

def cost (h A b q m h' A' b' m' B' C' E' : ℝ) :=
  h' + 2 * (4 * q) * A + 2 * 2 * A' +
    (4 * q * b + 2 * b') * q + ((4 * q * m + 2 * m') * h + 2 * m * h') +
    2 * B' + 2 * C' + 2 * E'

theorem cost_bound {L h A b q m L' h' A' b' m' B' C' E' : ℝ}
    {H₀ A₀ b₀ m₀ H₁ A₁ b₁ m₁ B₁ C₁ E₁ : ℝ}
    (hL : |L| ≤ 2) (hl : |L'| ≤ 4 * |q|) (hh : |h| ≤ H₀) (ha : |A| ≤ A₀)
    (hb : |b| ≤ b₀) (hm : |m| ≤ m₀) (hh' : |h'| ≤ H₁) (ha' : |A'| ≤ A₁)
    (hb' : |b'| ≤ b₁) (hm' : |m'| ≤ m₁)
    (hB : |B'| ≤ B₁) (hC : |C'| ≤ C₁) (hE : |E'| ≤ E₁) :
    |strong L h A b q m L' h' A' b' m' B' C' E'| ≤
      cost H₀ A₀ b₀ |q| m₀ H₁ A₁ b₁ m₁ B₁ C₁ E₁ := by
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  have hu {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a*b| ≤ c*d := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hv : |(2:ℝ)| ≤ 2 := (abs_of_nonneg h₂).le
  have hw {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a+b| ≤ c+d :=
    (abs_add_le ..).trans (add_le_add ha hb)
  have h₀ := hw (hw ((abs_neg _).le.trans hh') (hu (hu hv hl) ha)) (hu (hu hv hL) ha')
  have h₁ := hu (hw (hu hl hb) (hu hL hb')) (le_refl |q|)
  have h₃ := hw (hu (hw (hu hl hm) (hu hL hm')) hh) (hu (hu hL hm) hh')
  have hs := (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add h₀ h₁)) h₃)
  exact hw (hw (hw hs (hu hv hB)) (hu hv hC)) (hu hv hE)

end Products
end Curvature.Initial.ForcedStrip.Forcing
