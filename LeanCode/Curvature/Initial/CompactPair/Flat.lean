import Curvature.Initial.CompactPair.Basic
import Curvature.Initial.ScalarFreeze.Pair
import Curvature.Initial.ScalarPackets.Support

/-!
# The two flat Fourier outputs are orthogonal

Multiply the actual spectral representatives by the two angular
backgrounds. Their zero extensions stay supported on disjoint
caps, so the unitary inverse transforms have zero pairing.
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

open ScalarAssembly (AngleSupport inverse)
open scoped InnerProductSpace

theorem disjoint : Disjoint P.pair.left.cap P.pair.right.cap := by
  refine disjoint_left.mpr fun w h₁ h₂ => ?_
  have hd := P.pair.separated
  have hh := dist_triangle_left P.pair.left.center P.pair.right.center w
  have hp := mul_pos (zero_lt_one.trans_le P.caps.radius) P.caps.scale_pos
  linarith only [hd,hh,mem_closedBall.mp h₁,mem_closedBall.mp h₂,hp,
    mul_le_mul_of_nonneg_right P.pair.lower P.caps.scale_pos.le]

variable {A : Caps} (D : Side A) {G : Geometry} {b : Symbol G.R₀}
    {L : ℝ} (hb : S1 G b L) (hl : 0 ≤ L) (v : D.inputs)

def flatAmplitude {R₀ : ℝ} (b : Symbol R₀) (z : Ambient × Sphere) :=
  b.background z.2

def flatInput {R₀ : ℝ} (b : Symbol R₀) (ξ : Ambient) :=
  b.background (unit ξ) * D.rep v ξ

def flatOutput {R₀ : ℝ} (b : Symbol R₀) :=
  Bounds.integral flat (flatAmplitude b) (D.rep v)

include hb hl

omit hl in
theorem background_le (w : Sphere) (hl : 0 ≤ L) : ‖b.background w‖ ≤ L :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (hb.pointwise hl w 0)

theorem flat_bounded : Bounds.Bounded (flatAmplitude b) :=
  ⟨b.background_regular.continuous.measurable.comp measurable_snd,
    L,hl,fun z => background_le hb z.2 hl⟩

theorem input_mem : MemLp (flatInput D v b) 2 volume := by
  have hh := (Lp.memLp v.val).ae_eq (D.rep_ae v).symm
  have hm := (b.background_regular.continuous.measurable.comp Differentiate.unit_measurable).mul
    (D.rep_measurable v)
  exact MemLp.of_le_mul (c := L) hh hm.aestronglyMeasurable (.of_forall fun ξ => by
    rw [flatInput,norm_mul]
    exact mul_le_mul_of_nonneg_right (background_le hb _ hl) (norm_nonneg _))

omit hb hl in
def weighted (hb : S1 G b L) (hl : 0 ≤ L) (v : D.inputs) : Bounds.D :=
  ⟨(input_mem D hb hl v).toLp _,by
    refine D.bounded ?_
    filter_upwards [(input_mem D hb hl v).coeFn_toLp] with ξ he hξ
    rw [he,flatInput,D.rep_off v hξ,mul_zero]⟩

theorem weighted_ae : ⇑(weighted D hb hl v).val =ᵐ[volume] flatInput D v b :=
  (input_mem D hb hl v).coeFn_toLp

theorem support : AngleSupport (weighted D hb hl v) D.cap := by
  filter_upwards [weighted_ae D hb hl v] with ξ he hξ
  rw [he,flatInput,D.rep_off v (fun h => hξ h.2),mul_zero]

theorem flat_eq : flatOutput D v b = inverse (weighted D hb hl v) := by
  funext x
  have he := Bounds.inverse (v := flat) (weighted D hb hl v) (x := x) (fun _ => rfl)
  refine Eq.trans ?_ he
  rw [flatOutput,Bounds.integral,Bounds.integral]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  filter_upwards [weighted_ae D hb hl v] with ξ hξ
  by_cases hz : ξ = 0
  · simp [Bounds.kernel,hz]
  simp only [Bounds.kernel,if_neg hz,hξ,flatInput,flatAmplitude,smul_eq_mul]
  ring

theorem flat_mem : MemLp (flatOutput D v b) 2 volume := by
  rw [flat_eq D hb hl]
  exact ScalarAssembly.inverse_mem _

omit hb hl

variable (f : P.pair.left.inputs) (g : P.pair.right.inputs)

theorem flat_zero :
    (∫ x, flatOutput P.pair.left f P.b x * star (flatOutput P.pair.right g P.c x)) = 0 := by
  have hd := zero_le_one.trans P.size
  rw [flat_eq _ P.S1_b hd,flat_eq _ P.S1_c hd]
  refine Eq.trans (ScalarAssembly.inverse_pair _ _) ?_
  exact (support _ P.S1_b hd _).orthogonal (support _ P.S1_c hd _) (disjoint P)

end Curvature.Initial.CompactPair
