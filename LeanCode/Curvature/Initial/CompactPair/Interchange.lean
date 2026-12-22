import Curvature.Initial.CompactPair.Cutoff

/-!
# Compactly supported frequency expansion

Fubini is applied separately to the two compactly supported terms.
Only the angular backgrounds and the metric differ between the
two applications. The normalization is included twice.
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

variable (f : P.pair.left.inputs) (g : P.pair.right.inputs)

def localTerm (v : Seed) (b c : Amplitude) (z : Frequencies × Ambient) :=
  mass P f g z.1 * (oscillation v z.1 z.2 *
    (cut P z.2 * (b (z.2,unit z.1.1) * star (c (z.2,unit z.1.2)))))

def integralAt (μ : Measure Ambient) (v : Seed) (b c : Amplitude) (q : Frequencies) :=
  ∫ x, oscillation v q x * (cut P x * (b (x,unit q.1) * star (c (x,unit q.2)))) ∂μ

variable {v : Seed} {b c : Amplitude}

theorem local_measurable (hv : Measurable v) (hb : Measurable b) (hc : Measurable c) :
    Measurable (localTerm P f g v b c) := by
  have ha : Measurable (fun z : Frequencies × Ambient => b (z.2,unit z.1.1)) :=
    hb.comp (measurable_snd.prodMk (Differentiate.unit_measurable.comp measurable_fst.fst))
  have hd : Measurable (fun z : Frequencies × Ambient => c (z.2,unit z.1.2)) :=
    hc.comp (measurable_snd.prodMk (Differentiate.unit_measurable.comp measurable_fst.snd))
  exact ((mass_measurable P f g).comp measurable_fst).mul
    ((measurable_oscillation hv).mul (((cut_smooth P).continuous.measurable.comp measurable_snd).mul
      (ha.mul (Complex.conjCLE.continuous.measurable.comp hd))))

variable (μ : Measure Ambient) [IsLocallyFiniteMeasure μ]

theorem local_integrable (hv : Measurable v) (hb : Bounds.Bounded b) (hc : Bounds.Bounded c) :
    Integrable (localTerm P f g v b c) ((frequencies P).prod μ) := by
  obtain ⟨B,hB,hb'⟩ := hb.bound
  obtain ⟨C,hC,hc'⟩ := hc.bound
  have hi : Integrable (cut P) μ :=
    (cut_smooth P).continuous.integrable_of_hasCompactSupport (cut_compact P)
  refine ((mass_integrable P f g).norm.mul_prod (hi.norm.mul_const (B*C))).mono'
    (local_measurable P f g hv hb.measurable hc.measurable).aestronglyMeasurable ?_
  refine .of_forall fun z => ?_
  simp only [localTerm,norm_mul,oscillation_norm,norm_star,one_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (hb' _) (hc' _) (norm_nonneg _) hB) (norm_nonneg _)) (norm_nonneg _)

theorem integrated (hv : Measurable v) (hb : Bounds.Bounded b) (hc : Bounds.Bounded c) :
    Integrable (fun q => mass P f g q * integralAt P μ v b c q) (frequencies P) := by
  refine (local_integrable P f g μ hv hb hc).integral_prod_left.congr ?_
  exact .of_forall fun q => by simp only [localTerm,integralAt,integral_const_mul]

theorem expansion (v : Seed) (b c : Amplitude) (x : Ambient) :
    cut P x * (Bounds.integral v b (P.pair.left.rep f) x *
      star (Bounds.integral v c (P.pair.right.rep g) x)) =
    (normalization : ℂ)^2 * ∫ q, localTerm P f g v b c (q,x) ∂frequencies P := by
  rw [integral_eq,integral_eq,star_mul',
    show star (normalization : ℂ) = (normalization : ℂ) from Complex.conj_ofReal _]
  have he (f : Ambient → ℂ) (ν : Measure Ambient) :
      star (∫ y, f y ∂ν) = ∫ y, star (f y) ∂ν := (integral_conj ..).symm
  rw [he]
  have hh (A B : ℂ) :
      cut P x * ((normalization : ℂ) * A * ((normalization : ℂ) * B)) =
        (normalization : ℂ)^2 * (cut P x * (A * B)) := by ring
  rw [hh,← integral_prod_mul,← integral_const_mul]
  apply congrArg ((normalization : ℂ)^2 * ·)
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  simp only [term,localTerm,mass,oscillation,star_mul']
  ring

theorem interchange (hv : Measurable v) (hb : Bounds.Bounded b) (hc : Bounds.Bounded c) :
    (∫ x, cut P x * (Bounds.integral v b (P.pair.left.rep f) x *
      star (Bounds.integral v c (P.pair.right.rep g) x)) ∂μ) =
    (normalization : ℂ)^2 * ∫ q, mass P f g q * integralAt P μ v b c q ∂frequencies P := by
  have hi := local_integrable P f g μ hv hb hc
  simp_rw [expansion P f g v b c]
  rw [integral_const_mul,← integral_prod_symm _ hi,integral_prod _ hi]
  simp only [localTerm,integralAt,integral_const_mul]

end Curvature.Initial.CompactPair
