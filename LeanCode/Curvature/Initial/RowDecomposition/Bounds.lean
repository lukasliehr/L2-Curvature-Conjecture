import Curvature.Initial.RowDecomposition.Powers
import Curvature.Initial.RowFields
import Curvature.Initial.RowHolder
import Curvature.Initial.CapTests

/-!
# Weighting a field on one side of the cap pair

Retain the lapse and the surviving symbol power in both kinds
of norm. The trace always uses the same angle as the field.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowDecomposition
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)
open RowFields (weight factor low high scaled frozen increment side symbol)
open CapIncrements (evaluate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open RowFields (Regular FirstBound)
variable {P : Pair} {s : Side} {j : ℕ} {f g : FieldFn} {A B : ℝ} {w : Sphere}

theorem bounded.mul (hf : bounded f) (hg : bounded g) : bounded (f*g) := by
  obtain ⟨a,ha,ha'⟩ := hf.bound
  obtain ⟨b,hb,hb'⟩ := hg.bound
  refine ⟨hf.measurable.mul hg.measurable,a*b,mul_nonneg ha hb,fun z => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul]
  exact mul_le_mul (ha' z) (hb' z) (norm_nonneg _) ha

theorem Regular_mul (hf : Regular P f) (hg : Regular P g) : Regular P (f*g) :=
  ⟨hf.continuous.mul hg.continuous,fun w x hx => by
    rw [Pi.mul_apply,Pi.mul_apply,hf.zero w x hx,zero_mul]⟩

theorem symbol_le (P : Pair) (s : Side) (w : Sphere) (x : Ambient) :
    ‖symbol P s w x‖ ≤ P.D := by
  cases s
  · exact P.S1_b.value_le (D_nonneg P) (x,w)
  rw [symbol,norm_star]
  exact P.S1_c.value_le (D_nonneg P) (x,w)

theorem bulk_le (P : Pair) (s : Side) (j : ℕ) (w : Sphere) (x : Ambient) :
    ‖bulk P s j w x‖ ≤ 2 * P.D ^ j := by
  rw [bulk,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (P.G.a_pos w x).le]
  exact mul_le_mul ((P.g2.lapse_bounds w x).2.trans (by norm_num))
    (pow_le_pow_left₀ (norm_nonneg _) (symbol_le P s w x) _) (by positivity) (by norm_num)

theorem bulk_bounded (P : Pair) (s : Side) (j : ℕ) : bounded (bulk P s j) := by
  have ha : Continuous (fun z : Ambient × Sphere => P.G.a z.2 z.1) :=
    (RowRegular.restrict (v := fun z => P.G.a z.2 z.1)
      (fun x w => SelectedCartesian.radial_a (RowFields.regular P) w x)).continuous
  have hd := D_nonneg P
  exact ⟨((Complex.continuous_ofReal.comp ha).mul
    ((RowRegular.symbol_smooth P s).continuous.pow j)).measurable,
    2 * P.D ^ j,by positivity,fun z => bulk_le P s j z.2 z.1⟩

theorem bulk_norm {α : Type} [MeasurableSpace α] {μ : Measure α} (P : Pair) (s : Side)
    (j : ℕ) (w : Sphere) {f : Ambient → ℂ} (v : α → Ambient) :
    eLpNorm (fun x => bulk P s j w (v x) * f (v x)) 2 μ ≤
      ENNReal.ofReal (2*P.D^j) * eLpNorm (fun x => f (v x)) 2 μ := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (bulk_le P s j w (v x)) (norm_nonneg _)

theorem bulk_two (hf : eLpNorm (f w) 2 volume ≤ ENNReal.ofReal A) (s : Side) (j : ℕ) :
    eLpNorm ((bulk P s j * f) w) 2 volume ≤ ENNReal.ofReal (2 * P.D ^ j * A) := by
  have hd := D_nonneg P
  rw [ENNReal.ofReal_mul (by positivity)]
  exact (bulk_norm P s j w (f := f w) id).trans (mul_le_mul_right hf _)

theorem bulk_trace (hf : P.G.traceSup w (f w) ≤ ENNReal.ofReal A) (s : Side) (j : ℕ) :
    P.G.traceSup w ((bulk P s j * f) w) ≤ ENNReal.ofReal (2 * P.D ^ j * A) := by
  have hd := D_nonneg P
  rw [ENNReal.ofReal_mul (by positivity)]
  refine iSup_le fun t => (bulk_norm P s j w (μ := P.G.area w t) (f := f w)
    Subtype.val).trans (mul_le_mul_right ?_ _)
  exact (le_iSup (fun y => eLpNorm (fun x : P.G.level w y => f w x.val) 2 (P.G.area w y)) t).trans hf

theorem from_fourth (hf : Regular P f) (hg : Regular P g)
    (ha : 0 ≤ A) (hb : eLpNorm (f w) 4 volume ≤ ENNReal.ofReal A)
    (hc : eLpNorm (g w) 4 volume ≤ ENNReal.ofReal B) :
    eLpNorm ((f*g) w) 2 volume ≤ ENNReal.ofReal (A*B) := by
  rw [ENNReal.ofReal_mul ha]
  exact (RowHolder.four (hf.slice w).aestronglyMeasurable (hg.slice w).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_mul (f w x) (g w x)).le)).trans (mul_le_mul' hb hc)

end Curvature.Initial.RowDecomposition
