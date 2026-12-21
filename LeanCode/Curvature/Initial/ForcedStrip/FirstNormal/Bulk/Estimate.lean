import Curvature.Initial.ForcedStrip.VectorTrace.Continuity.Magnitude
import Curvature.Initial.ForcedStrip.Volume.Chart

/-!
# Real scalar products on the geometric strip

For `st:initial-angular:W-bounds`, track continuity together with each
integral bound. The product rules below use either the two fourth
norms or the actual pointwise supremum on the same closed strip.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame times dV derivativeLength)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH stripLp stripSup mixedComponents)
open Low (vectorSize kArray)
open VectorTrace (normalForm magnitude_continuous)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}

namespace Bulk

structure Estimate (F : Phase) (g : Field) (w : Sphere) (p : ℝ≥0∞)
    (u : Ambient → ℝ) (A : ℝ≥0∞) : Prop where
  continuous : ContinuousOn u (F.S w)
  bound : stripLp F g w p u ≤ A

namespace Estimate

variable {u v : Ambient → ℝ} {A B p : ℝ≥0∞}

theorem measurable (hu : Estimate F g w p u A) :
    AEStronglyMeasurable u ((dV g).restrict (F.S w)) :=
  hu.continuous.aestronglyMeasurable (Volume.closed w F).measurableSet

theorem compare (hu : Estimate F g w p u A) (hv : ∀ x ∈ F.S w, 0 ≤ v x)
    (he : ∀ x ∈ F.S w, v x ≤ u x) : stripLp F g w p v ≤ A := by
  refine le_trans (eLpNorm_mono_ae ?_) hu.bound
  filter_upwards [ae_restrict_mem (μ := dV g) (Volume.closed w F).measurableSet] with x hx
  rw [Real.norm_of_nonneg (hv x hx),Real.norm_eq_abs]
  exact (he x hx).trans (le_abs_self _)

theorem add (hu : Estimate F g w p u A) (hv : Estimate F g w p v B)
    (hp : 1 ≤ p) :
    Estimate F g w p (fun x => u x + v x) (A+B) :=
  ⟨hu.continuous.add hv.continuous,
    (eLpNorm_add_le hu.measurable hv.measurable hp).trans
      (add_le_add hu.bound hv.bound)⟩

theorem scale (hu : Estimate F g w p u A) (n : ℕ) :
    Estimate F g w p (fun x => (n:ℝ) * u x) ((n:ℝ≥0∞) * A) := by
  refine ⟨continuousOn_const.mul hu.continuous,?_⟩
  change eLpNorm ((n:ℝ) • u) p _ ≤ _
  rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  exact mul_le_mul_right hu.bound _

theorem product (hu : Estimate F g w 4 u A) (hv : Estimate F g w 4 v B) :
    Estimate F g w 2 (fun x => u x * v x) (A*B) := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  exact ⟨hu.continuous.mul hv.continuous,
    (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      hv.measurable hu.measurable).trans (mul_le_mul' hu.bound hv.bound)⟩

theorem sq (hu : Estimate F g w 4 u A) :
    Estimate F g w 2 (fun x => u x ^ 2) (A^2) := by
  simpa only [_root_.sq] using hu.product hu

theorem right (hu : Estimate F g w p u A) (hv : ContinuousOn v (F.S w)) :
    Estimate F g w p (fun x => u x * v x) (A * stripSup F w v) := by
  refine ⟨hu.continuous.mul hv,?_⟩
  rw [mul_comm]
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hu.measurable ?_)
    (mul_le_mul_right hu.bound _)
  filter_upwards [ae_restrict_mem (μ := dV g) (Volume.closed w F).measurableSet] with x hx
  rw [enorm_mul,mul_comm]
  exact mul_le_mul_left (show ‖v x‖ₑ ≤ stripSup F w v from le_iSup₂_of_le x hx le_rfl) _

theorem left (hu : Estimate F g w p u A) (hv : ContinuousOn v (F.S w)) :
    Estimate F g w p (fun x => v x * u x) (stripSup F w v * A) := by
  simpa only [mul_comm] using hu.right hv

end Estimate
end Bulk
end Curvature.Initial.ForcedStrip.FirstNormal
