import Curvature.Initial.HorizontalCalculus.Multiplier
import Curvature.Initial.ForcedStrip.Norms.Representative

/-!
# Finite operator matrices on horizontal Sobolev classes

Entries act on distributions by multiplication in the horizontal
chart. The displayed norm uses sums of component norms, while
continuity refers to the equivalent finite product topology.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Norms (testProduct testProduct_apply)
open Sobolev.VectorDistribution (evaluate)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {b D : ℝ}

def total (v : Row ι b) : ℝ := ∑ i, ‖v i‖

theorem total_nonneg (v : Row ι b) : 0 ≤ total v :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem row_eq (v : Row ι b) : rowSize v = ENNReal.ofReal (total v) := by
  rw [rowSize,total,ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  simp only [ofReal_norm]

theorem total_le (v : Row ι b) : total v ≤ Fintype.card ι * ‖v‖ := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
    Finset.sum_le_sum (s := Finset.univ) fun i _ => norm_le_pi_norm v i

theorem represents_sum {f : ι → Scalar} {u : Row ι b} (h : ∀ i, Represents (f i) (u i)) :
    Represents (fun y => ∑ i, f i y) (∑ i, u i) := by
  simpa only [one_smul,one_mul] using ForcedStrip.Norms.Represents.sum h (fun _ => 1)

namespace Rows

variable {m : ι → Scalar} (h : ∀ i, Mult (m i) b D)

def apply : Row ι b →L[ℂ] Horizontal b :=
  ∑ i, (h i).act.op.comp (ContinuousLinearMap.proj i)

theorem apply_eq (u : Row ι b) : apply h u = ∑ i, (h i).act.op (u i) := by
  rw [apply,sum_apply]
  rfl

theorem bound (u : Row ι b) : ‖apply h u‖ ≤ D * total u := by
  rw [apply_eq,total,Finset.mul_sum]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i).act.estimate _)

theorem acts (u : Row ι b) : Acts m u (apply h u) := by
  intro φ
  refine ⟨fun i => testProduct _ (h i).smooth φ,fun i y => ?_,?_⟩
  · rw [testProduct_apply,mul_comm]
  change evaluate b φ (apply h u) = _
  rw [apply_eq,map_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).act.distribution (h i).smooth (u i) φ

theorem smooth {f : ι → Scalar} {u : Row ι b} (hu : Charts f u) :
    Represents (fun y => ∑ i, m i y * f i y) (apply h u) :=
  (acts h u).agrees hu (fun i => (h i).smooth.continuous)

def matrix {v : κ → ι → Scalar} (h : ∀ j i, Mult (v j i) b D) :
    Row ι b →L[ℂ] Row κ b := ContinuousLinearMap.pi fun j => apply (h j)

theorem matrix_bound {v : κ → ι → Scalar} (h : ∀ j i, Mult (v j i) b D) (u : Row ι b) :
    rowSize (matrix h u) ≤ ENNReal.ofReal (Fintype.card κ * D) * rowSize u := by
  have he : total (matrix h u) ≤ Fintype.card κ * (D * total u) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) fun j _ => bound (h j) u
  rw [row_eq,row_eq,← ENNReal.ofReal_mul' (total_nonneg _),mul_assoc]
  exact ENNReal.ofReal_le_ofReal he

end Rows

end Curvature.Initial.HorizontalCalculus
