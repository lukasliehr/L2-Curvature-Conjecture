import Curvature.Initial.CompactPair.Flat
import Curvature.Initial.CompactPair.Absolute
import Curvature.Initial.RowHolder

/-!
# Compact perturbation of the Fourier output

The cap synthesis is the normalized Cartesian integral on the
given spectral set. On the flat exterior both the phase and the
symbol agree pointwise with the background. Continuity and compact
support give L² of the difference without a cap synthesis bound.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CompactPair
open Angular (Sphere Space)
open Parabolic.Graph (Ambient Field)
open DiagonalCaps (Geometry Caps Side pairing)
open Inversion (Seed Amplitude flat)
open Differentiate (unit normalization)
open StructuredSymbol (Pair Symbol S1)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

variable {A : Caps} (D : Side A) {G : Geometry} {b : Symbol G.R₀}
    {L : ℝ} (hb : S1 G b L) (hl : 0 ≤ L) (v : D.inputs)

def term (u : Seed) (b : Amplitude) (x ξ : Ambient) :=
  wave u x ξ * D.rep v ξ * b (x,unit ξ)

theorem integral_eq (u : Seed) (b : Amplitude) (x : Ambient) :
    Bounds.integral u b (D.rep v) x =
      (normalization : ℂ) * ∫ ξ in D.spectral, term D v u b x ξ := by
  rw [Bounds.integral,Complex.real_smul,← integral_indicator D.spectral_borel]
  apply congrArg ((normalization : ℂ) * ·)
  apply integral_congr_ae
  refine .of_forall fun ξ => ?_
  by_cases hx : ξ ∈ D.spectral
  · rw [indicator_of_mem hx,Bounds.kernel,if_neg (D.ne_zero hx),smul_eq_mul]
    rfl
  rw [indicator_of_notMem hx,Bounds.kernel,D.rep_off v hx]
  simp

include hb hl

theorem output_eq : output D G b.value v = Bounds.integral G.u b.value (D.rep v) := by
  rw [output,D.T_normalized G (hb.bounded hl)]
  exact (Bounds.representative G.smooth.continuous.measurable (hb.bounded hl)
    (D.includeInput v) (D.rep_ae v)).2.symm

theorem output_continuous : Continuous (output D G b.value v) := by
  rw [output,D.T_normalized G (hb.bounded hl)]
  exact ScalarAssembly.operator_continuous G.smooth.continuous (hb.bounded hl)
    (fun w => (b.value_spatial w).continuous) (D.includeInput v)

theorem flat_continuous : Continuous (flatOutput D v b) := by
  rw [flat_eq D hb hl]
  exact (ScalarAssembly.inverse_spec _).1

theorem exterior {x : Ambient} (hx : G.R₀ ≤ ‖x‖) :
    output D G b.value v x = flatOutput D v b x := by
  rw [output_eq D hb hl,flatOutput,integral_eq,integral_eq]
  apply congrArg ((normalization : ℂ) * ·)
  apply integral_congr_ae
  exact .of_forall fun ξ => by rw [term,term,wave,wave,G.affine _ x hx,b.eq_background _ _ hx]; rfl

theorem output_mem : MemLp (output D G b.value v) 2 volume := by
  let V := output D G b.value v - flatOutput D v b
  have hc : Continuous V := (output_continuous D hb hl v).sub (flat_continuous D hb hl v)
  have hk : HasCompactSupport V := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:Ambient) G.R₀) fun x hx => ?_
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h =>
      hx (sub_eq_zero.mpr (exterior D hb hl v h.le)))
  simpa only [V,sub_add_cancel] using (hc.memLp_of_hasCompactSupport hk (p := 2)).add
    (flat_mem D hb hl v)

theorem output_metric (hs : ContDiff ℝ (∞:ℕ∞ω) G.g) : MemLp (output D G b.value v) 2 G.volumeG := by
  have hv : Inversion.Metric G.g := ⟨hs,G.positive⟩
  rw [G.volume_eq]
  exact ⟨(output_continuous D hb hl v).aestronglyMeasurable,
    (AuxiliaryMetric.compare hv G.elliptic _ 2).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (output_mem D hb hl v).2)⟩

omit hb hl

variable (f : P.pair.left.inputs) (g : P.pair.right.inputs)

theorem mem_left : MemLp (output P.pair.left P.G P.b.value f) 2 P.G.volumeG :=
  output_metric _ P.S1_b (zero_le_one.trans P.size) _ P.metric_smooth

theorem mem_right : MemLp (output P.pair.right P.G P.c.value g) 2 P.G.volumeG :=
  output_metric _ P.S1_c (zero_le_one.trans P.size) _ P.metric_smooth

end Curvature.Initial.CompactPair
