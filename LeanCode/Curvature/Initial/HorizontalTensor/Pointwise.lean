import Curvature.Initial.HorizontalTensor.Slots
import Curvature.Initial.HorizontalCalculus.Chart

/-!
# Pointwise comparison for the two derivative arrays

The frame index of a derivative column is tangential. Every
index carried by the differentiated tensor remains ambient.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open ForcedStrip
open ForcedStrip (Phase Types Slot AmbientTensor)
open ForcedStrip.Norms (Horizontal Represents size leafLp)
open ForcedStrip.Leaf (ComplexField Columns part combined pull tensorSize lpRow SmoothRow
  MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow FirstOrderGraph Completed)
open HorizontalCalculus (LeafData symbols)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

open Norms (length_nonneg)
open HorizontalCalculus (smooth_pull)

def slotCost (r t : ℕ) := 27 * ((r:ℝ) + t + 1) * Norms.cost r t

theorem slotCost_le (r t : ℕ) : Norms.cost r t ≤ slotCost r t :=
  le_mul_of_one_le_left (Norms.cost_nonneg _ _) (by
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) t])

theorem slotCost_one (r t : ℕ) : 1 ≤ slotCost r t :=
  (lengthCost_one _ _).trans (slotCost_le _ _)

theorem slotCost_pos (r t : ℕ) : 0 < slotCost r t :=
  zero_lt_one.trans_le (slotCost_one _ _)

theorem sym_nonneg (g F w s y) : 0 ≤ symbols g F w s y := norm_nonneg _

theorem tensor_nonneg (g : Field) (u : ComplexField r t) (x : Ambient) :
    0 ≤ tensorSize g u x := Real.sqrt_nonneg _

theorem column_nonneg (g : Field) (v : Columns r t) (x : Ambient) :
    0 ≤ columnSize g v x := Real.sqrt_nonneg _

theorem single_column (g : Field) (x : Ambient) (v : Columns r t) (i : Fin 2) :
    tensorSize g (v i) x ≤ columnSize g v x :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => tensorSize g (v i) x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem column_sum (g : Field) (v : Columns r t) (x : Ambient) :
    columnSize g v x ≤ ∑ j, tensorSize g (v j) x :=
  Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => tensor_nonneg ..,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => tensor_nonneg ..⟩

theorem coefficient_eq (g : Field) (F : Phase) (w : Sphere) (s : ℝ) (u : ComplexField r t) :
    Leaf.coefficient g F w s u = lpRow F g w s ⊤ u +
      columnNorm F g w s (derivativeColumns F g w u) := by
  refine congrArg (_root_.HAdd.hAdd (lpRow F g w s ⊤ u)) ?_
  unfold columnNorm
  apply congrArg (leafLp F g w s 2)
  funext x
  have he (j) : tensorSize g (derivativeColumns F g w u j) x ^ 2 =
      Norms.length (g x) (F.tensorD g w (part Complex.re u) x (F.leafFrame g w x j))^2 +
      Norms.length (g x) (F.tensorD g w (part Complex.im u) x (F.leafFrame g w x j))^2 := by
    have hr : part Complex.re (derivativeColumns F g w u j) x =
        F.tensorD g w (part Complex.re u) x (F.leafFrame g w x j) := by
      ext i
      simp [part,derivativeColumns]
    have hi : part Complex.im (derivativeColumns F g w u j) x =
        F.tensorD g w (part Complex.im u) x (F.leafFrame g w x j) := by
      ext i
      simp [part,derivativeColumns]
    rw [tensorSize,combined,Norms.magnitude,Norms.magnitude,hr,hi,Real.sq_sqrt (by positivity)]
  simp only [combined,Phase.tensorPLength,columnSize,he,Finset.sum_add_distrib,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

variable {u : ComplexField r t}
local notation "E" => derivativeColumns F g w

include h

theorem connection_error (u : ComplexField r t) (y v : Plane) (I : Slot r t) :
    ‖slots (connection g (F.X w (s,y)) (F.push w s y v)) (fun J => pull F w s (u J) y) I‖ ≤
      slotCost r t * ‖v‖ * (symbols g F w s y * tensorSize g u (F.X w (s,y))) := by
  let L := connection g (F.X w (s,y)) (F.push w s y v)
  let M := 9 * ‖v‖ * symbols g F w s y * (Norms.cost r t * tensorSize g u (F.X w (s,y)))
  have hh (i j : Fin 3) (J : Slot r t) : ‖(L i j : ℂ) * pull F w s (u J) y‖ ≤ M := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (connection_le h y v i j) (component_le h _ _ _) (norm_nonneg _)
      (mul_nonneg (by positivity) (sym_nonneg ..))
  have hs {n : ℕ} (a b : Fin n → Fin 3 → Fin 3) (z : Fin n → Fin 3 → Slot r t) :
      ‖∑ i, ∑ k, (L (a i k) (b i k) : ℂ) * pull F w s (u (z i k)) y‖ ≤ n * (3 * M) := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ =>
      (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => hh _ _ _)).trans_eq ?_)
    simp
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity) (sym_nonneg ..))
    (mul_nonneg (Norms.cost_nonneg ..) (tensor_nonneg ..))
  refine (norm_sub_le ..).trans ((add_le_add
    (hs (fun i _ => I.1 i) (fun _ k => k) (fun i k => (Function.update I.1 i k,I.2)))
    (hs (fun _ k => k) (fun j _ => I.2 j) (fun j k => (I.1,Function.update I.2 j k)))).trans ?_)
  unfold M at hM ⊢
  unfold slotCost
  linarith only [hM]

theorem directional_le (u : ComplexField r t) (y : Plane) (i : Fin 2) (I : Slot r t) :
    ‖directional F g w u (F.X w (s,y)) I (F.push w s y (axis i))‖ ≤
      4 * Norms.cost r t * columnSize g (E u) (F.X w (s,y)) := by
  obtain ⟨c,hc,he⟩ := push_frame h y i
  rw [he,map_sum]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => 2 * (Norms.cost r t * columnSize g (E u) (F.X w (s,y)))) fun j _ => ?_).trans_eq ?_)
  · rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hc j)
      ((component_le h _ (E u j) I).trans (mul_le_mul_of_nonneg_left
        (single_column g _ (E u) j) (Norms.cost_nonneg _ _))) (norm_nonneg _) (by norm_num)
  simp
  ring

theorem partial_le (hu : SmoothRow F w s u) (y : Plane) (i : Fin 2) (I : Slot r t) :
    ‖classicalGradient (pull F w s (u I)) y i‖ ≤
      4 * slotCost r t * (columnSize g (E u) (F.X w (s,y)) +
        symbols g F w s y * tensorSize g u (F.X w (s,y))) := by
  have he := connection_error h u y (axis i) I
  rw [Sobolev.norm_axis,mul_one] at he
  have hd := directional_le h u y i I
  rw [slot_formula hu h.time] at hd
  have hn := mul_nonneg (slotCost_pos r t).le
    (mul_nonneg (sym_nonneg g F w s y) (tensor_nonneg g u (F.X w (s,y))))
  have hb := mul_le_mul_of_nonneg_right (slotCost_le r t)
    (column_nonneg g (E u) (F.X w (s,y)))
  change ‖fderiv ℝ (pull F w s (u I)) y (axis i)‖ ≤ _
  have hx := (norm_sub_le _ _).trans (add_le_add hd he)
  rw [add_sub_cancel_right] at hx
  linarith only [hn,hb,hx]

end Curvature.Initial.HorizontalTensor
