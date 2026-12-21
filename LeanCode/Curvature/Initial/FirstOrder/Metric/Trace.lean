import Curvature.Initial.FirstOrder.Metric.Global
import Curvature.Initial.FirstOrder.Pull
import Curvature.Initial.FirstOrder.Trace

/-!
# The metric derivative on every horizontal slice

Lemma `st:fd067-1:graph-first-order`. The unweighted L² fields
of the pulled-back array and of its differential are controlled
before taking any trace. Their common continuous path identifies
the half-order representative at each endpoint as well.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FirstOrder.Metric
open Parabolic.Graph (Field Ambient Label Φ)
open RicciCoordinates (grad)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open Continuity (times box)
open Sobolev (Hs)

abbrev Path (b : ℝ) := C(times b,Hs.realSpace (1/2) 2 Array)

def Represents (g : Field) (f : Label → ℝ) {b : ℝ} (z : Path b) : Prop :=
  ∀ t : times b, ⇑(Hs.realPhysical (by norm_num) (z t)) =ᵐ[volume]
    fun y => G g (Φ f (t,y))

def traceSize (g : Field) (f : Label → ℝ) {b : ℝ} (z : Path b) :=
  ⨆ t : times b, ‖z t‖ₑ + eLpNorm (fun y => G g (Φ f (t,y))) 4 volume

variable {C ε b : ℝ} {g : Field} {f dt : Label → ℝ}
    (h : GraphMeasures.Data b g f dt)
    (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (hsize : eLpNorm (partialLength g) 2 volume + eLpNorm (secondPartialLength g) 2 volume ≤
      ENNReal.ofReal (√2 * C * ε))

theorem traces_bound {z : Path b} (hz : Represents g f z) :
    traceSize g f z ≤ (1 + planeCost) * ‖z‖ₑ := by
  refine iSup_le fun t => ?_
  have hi := (leaf_norms (hz t)).2
  have he : ‖z t‖ₑ ≤ ‖z‖ₑ := enorm_le_iff_norm_le.mpr (z.norm_coe_le_norm t)
  rw [add_mul,one_mul]
  exact add_le_add he (hi.trans (mul_le_mul_right he _))

private theorem trace_budget (hC : 1 ≤ C) (_hε : 0 ≤ ε) :
    2 * (64 * ENNReal.ofReal (√2 * C * ε) + 8 * (64 * ENNReal.ofReal (√2 * C * ε))) =
      ENNReal.ofReal (traceCost C * ε) := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  rw [traceCost,abs_of_nonneg hc,
    show 1152 * √2 * C * ε = 1152 * (√2 * C * ε) by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1152),ENNReal.ofReal_ofNat]
  ring

include h hsize

theorem product_bounds :
    eLpNorm (G g ∘ Φ f) 2 (product b) ≤ 64 * ENNReal.ofReal (√2 * C * ε) ∧
    eLpNorm (ProductTrace.diff (G g ∘ Φ f)) 2 (product b) ≤
      8 * (64 * ENNReal.ofReal (√2 * C * ε)) := by
  have hc : ContDiff ℝ 1 (G g) := (G_smooth h.metric).of_le (by simp)
  have he : eLpNorm (fderiv ℝ (G g)) 2 volume ≤ eLpNorm (secondPartialLength g) 2 volume :=
    eLpNorm_mono fun x => (op_bound h.metric x).trans (le_abs_self _)
  have hf := product_full h hc.continuous (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hd := product_full h (hc.continuous_fderiv one_ne_zero) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [G_norms] at hf
  exact ⟨hf.trans (mul_le_mul_right (le_self_add.trans hsize) _),
    (product_derivative h hc.contDiffOn).trans (mul_le_mul_right
      (hd.trans (mul_le_mul_right (he.trans (le_add_self.trans hsize)) _)) _)⟩

include hC hε in
theorem trace_path : ∃ z : Path b, Represents g f z ∧ ‖z‖ₑ ≤ ENNReal.ofReal (traceCost C * ε) := by
  have hc : ContDiff ℝ 1 (G g) := (G_smooth h.metric).of_le (by simp)
  have hu := pull_smooth h hc.contDiffOn
  obtain ⟨hf,hd⟩ := product_bounds h hsize
  have hf' : MemLp (G g ∘ Φ f) 2 (product b) :=
    ⟨hu.continuousOn.aestronglyMeasurable (GraphMeasures.measurable_box b),
      hf.trans_lt (by finiteness)⟩
  have hd' : MemLp (ProductTrace.diff (G g ∘ Φ f)) 2 (product b) :=
    ⟨diff_measurable h.lower hu,hd.trans_lt (by finiteness)⟩
  obtain ⟨z,hz,hbound⟩ := traces h.lower hu hf' hd'
  exact ⟨z,hz,hbound.trans ((mul_le_mul_right (add_le_add hf hd) _).trans_eq
    (trace_budget hC hε))⟩

end Curvature.Initial.FirstOrder.Metric
