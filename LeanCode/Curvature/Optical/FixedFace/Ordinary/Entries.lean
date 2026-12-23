import Curvature.Optical.FixedFace.Ordinary.Gauss
import Curvature.Optical.FixedFace.Ordinary.Screens
import Curvature.Strategy.Schematic

/-!
# Entries of the face fields in the screen frame

For `st:first-optical:fixed-ordinary:energy`. In the orthonormal screen frame of the section every
entry of a field is at most its length, and the length is at most a multiple of a common bound for
the entries. The rows are used through these two facts.
-/

open Filter Function Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open DivCurl (arrayNorm)
open Heat.Plane (X)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField)
open Strategy (entry_le_norm norm_le_sum)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

theorem norm_le_card {ι : Type*} [Fintype ι] {u : ι → ℝ} {M : ℝ} (h : ∀ i, |u i| ≤ M) :
    arrayNorm u ≤ Fintype.card ι * M :=
  (norm_le_sum u).trans ((Finset.sum_le_card_nsmul _ _ M fun i _ => h i).trans_eq
    (by rw [nsmul_eq_mul,Finset.card_univ]))

/-- Two sided bound of a product. -/
theorem product_bounds {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) :
    -(x*y) ≤ a*b ∧ a*b ≤ x*y :=
  abs_le.mp ((abs_mul a b).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)))

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base} (hz : z ∈ domain s) {r : ℕ}

local notation "𝔭" => C.faceIn v z
local notation "f" => screenFrame C v hs z

theorem vec_one {E : Type*} (g : Fin 1 → E) : g = ![g 0] := funext fun i => by fin_cases i; rfl

theorem vec_two {E : Type*} (g : Fin 2 → E) : g = ![g 0,g 1] :=
  funext fun i => by fin_cases i <;> rfl

theorem vec_three {E : Type*} (g : Fin 3 → E) : g = ![g 0,g 1,g 2] :=
  funext fun i => by fin_cases i <;> rfl

include hz

/-- The length of a face field in the screen frame. -/
theorem length_frame (R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ) :
    (C.plane v hs).length (C.faceField v R) z = arrayNorm fun w : Fin r → Fin 2 =>
      R 𝔭 fun i => f (w i) :=
  C.length_face v hs (C.plane_axes v hs hz) R

theorem entry_one (R : ChartPoint → ChartSpace [×1]→L[ℝ] ℝ) (i : Fin 2) :
    |R 𝔭 ![f i]| ≤ (C.plane v hs).length (C.faceField v R) z := by
  rw [C.length_frame v hs hz]
  refine le_of_eq_of_le ?_ (entry_le_norm _ fun _ => i)
  rw [vec_one fun j : Fin 1 => f ((fun _ => i) j)]

theorem entry_two (R : ChartPoint → ChartSpace [×2]→L[ℝ] ℝ) (i j : Fin 2) :
    |R 𝔭 ![f i,f j]| ≤ (C.plane v hs).length (C.faceField v R) z := by
  rw [C.length_frame v hs hz]
  refine le_of_eq_of_le ?_ (entry_le_norm _ ![i,j])
  rw [vec_two fun k : Fin 2 => f (![i,j] k)]
  rfl

theorem bound_one {R : ChartPoint → ChartSpace [×1]→L[ℝ] ℝ} {M : ℝ}
    (h : ∀ i, |R 𝔭 ![f i]| ≤ M) : (C.plane v hs).length (C.faceField v R) z ≤ 2*M := by
  rw [C.length_frame v hs hz]
  refine (norm_le_card (M := M) fun w => ?_).trans (by norm_num)
  rw [vec_one fun j : Fin 1 => f (w j)]
  exact h _

theorem bound_two {R : ChartPoint → ChartSpace [×2]→L[ℝ] ℝ} {M : ℝ}
    (h : ∀ i j, |R 𝔭 ![f i,f j]| ≤ M) : (C.plane v hs).length (C.faceField v R) z ≤ 4*M := by
  rw [C.length_frame v hs hz]
  refine (norm_le_card (M := M) fun w => ?_).trans (by norm_num)
  rw [vec_two fun j : Fin 2 => f (w j)]
  exact h _ _

theorem length_value (g : ChartPoint → ℝ) :
    (C.plane v hs).length (C.onFace v g) z = |g 𝔭| :=
  C.length_onFace v hs (C.plane_axes v hs hz) g

omit hz in
private theorem gradient_entry {e : Fin 2 → X}
    (he : ∀ i j, ((C.plane v hs).P z.1).g z.2 (e i) (e j) = if i = j then 1 else 0)
    (F : SlabField 0 r) (l : Fin 2) (w : Fin r → Fin 2) :
    |form ((C.plane v hs).gradient F z) (Fin.cons (e l) fun i => e (w i))| ≤
      (C.plane v hs).length ((C.plane v hs).gradient F) z := by
  refine le_trans (le_of_eq ?_) ((entry_le_norm (fun w : Fin (r+1) → Fin 2 =>
    form ((C.plane v hs).gradient F z) (e ∘ w)) (Fin.cons l w)).trans_eq (norm_array he _).symm)
  exact congrArg (fun u => |form ((C.plane v hs).gradient F z) u|)
    (funext fun i => Fin.cases rfl (fun i => rfl) i)

/-- Entries of the section gradient. -/
theorem entry_gradient {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ}
    (hR : ContDiffOn ℝ ∞ R (Lapse.slab S)) (l : Fin 2) (w : Fin r → Fin 2) :
    |C.nablaP R 𝔭 (0,f l) fun i => f (w i)| ≤
      (C.plane v hs).length ((C.plane v hs).gradient (C.faceField v R)) z :=
  (congrArg abs (C.gradient_face v hs hR hz _ _)).symm.trans_le
    (C.gradient_entry v hs (C.plane_axes v hs hz) (C.faceField v R) l w)

/-- The length of the derivative along L is at most a multiple of a bound for its entries. -/
theorem length_DL {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ}
    (hR : ContDiffOn ℝ ∞ R (Lapse.slab S)) :
    (C.plane v hs).length ((C.plane v hs).DL (C.faceField v R)) z =
      (C.plane v hs).length (C.faceField v fun p => C.nablaP R p (L B C.U p)) z :=
  congrArg (Tensor.metricNorm ((C.plane v hs).flat z)) (C.DL_face v hs hR hz)

end Charts
end Curvature.Optical.FixedFace
