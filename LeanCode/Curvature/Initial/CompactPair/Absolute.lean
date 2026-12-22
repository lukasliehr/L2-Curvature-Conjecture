import Curvature.Initial.CompactPair.Basic

/-!
# Absolute integration of cap coefficients

The coefficient only needs to be measurable on the two caps.
Uniformity of its spatial first norm may depend on the pair.
Both radial divisors are bounded away from zero on the two
spectral sets, including when a spectral set is empty.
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

theorem measurable_wave {α : Type*} [MeasurableSpace α] {u : Seed} (hu : Measurable u)
    {x q : α → Ambient} (hx : Measurable x) (hq : Measurable q) :
    Measurable (fun z => wave u (x z) (q z)) :=
  ((measurable_const.mul (Complex.measurable_ofReal.comp hq.norm)).mul
    (Complex.measurable_ofReal.comp (hu.comp
      (hx.prodMk (Differentiate.unit_measurable.comp hq))))).cexp

theorem measurable_oscillation {u : Seed} (hu : Measurable u) :
    Measurable (fun z : Frequencies × Ambient => oscillation u z.1 z.2) :=
  (measurable_wave hu measurable_snd measurable_fst.fst).mul
    (Complex.conjCLE.continuous.measurable.comp
      (measurable_wave hu measurable_snd measurable_fst.snd))

variable (f : P.pair.left.inputs) (g : P.pair.right.inputs)

theorem mass_measurable : Measurable (mass P f g) :=
  ((P.pair.left.rep_measurable f).comp measurable_fst).mul
    (Complex.conjCLE.continuous.measurable.comp
      ((P.pair.right.rep_measurable g).comp measurable_snd))

theorem mass_integrable : Integrable (mass P f g) (frequencies P) :=
  (P.pair.left.rep_integrable f).integrableOn.mul_prod
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (P.pair.right.rep_integrable g)).integrableOn

theorem radii_measurable : Measurable radii :=
  (Complex.measurable_ofReal.comp measurable_fst.norm).mul
    (Complex.measurable_ofReal.comp measurable_snd.norm)

theorem weighted_integrable :
    Integrable (fun q => mass P f g q / radii q) (frequencies P) := by
  let c := P.caps.Λ / P.caps.C₀
  have hc : 0 < c := div_pos P.caps.Λ_pos P.caps.C₀_pos
  refine ((mass_integrable P f g).norm.div_const (c*c)).mono'
    ((mass_measurable P f g).div radii_measurable).aestronglyMeasurable ?_
  filter_upwards [ae_spectral P] with q hq
  rw [norm_div,radii,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (mul_le_mul (P.pair.left.norm_bounds hq.1).1 (P.pair.right.norm_bounds hq.2).1 hc.le
      (norm_nonneg _))

variable {M : Coefficient}

theorem kernel_measurable (h : Admissible P M) :
    AEStronglyMeasurable (kernel P f g M) ((frequencies P).prod P.G.volumeG) := by
  let ax := fun z : Frequencies × Ambient => (z.2,unit z.1.1,unit z.1.2)
  have hc : Measurable ax := measurable_snd.prodMk
    ((Differentiate.unit_measurable.comp measurable_fst.fst).prodMk
      (Differentiate.unit_measurable.comp measurable_fst.snd))
  have hm := (((mass_measurable P f g).div radii_measurable).comp measurable_fst).mul
    ((measurable_oscillation P.G.smooth.continuous.measurable).mul (h.borel.comp hc))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_spectral P)]
    with z hz
  have he : ax z ∈ region P := ⟨trivial,hz.1.2,hz.2.2⟩
  simp only [Pi.mul_apply,Function.comp_apply,onRegion,indicator_of_mem he]
  rfl

theorem kernel_norm (M : Coefficient) (q : Frequencies) (x : Ambient) :
    ‖kernel P f g M (q,x)‖ = ‖mass P f g q / radii q‖ * ‖M x (unit q.1) (unit q.2)‖ := by
  rw [kernel,norm_mul,norm_mul,oscillation_norm,one_mul]

theorem absolute (h : Admissible P M) :
    Integrable (kernel P f g M) ((frequencies P).prod P.G.volumeG) := by
  obtain ⟨A,hA,hb⟩ := h.uniform
  have hm := kernel_measurable P f g h
  have he (q : Frequencies) : (∫ x, ‖kernel P f g M (q,x)‖ ∂P.G.volumeG) =
      ‖mass P f g q / radii q‖ * ∫ x, ‖M x (unit q.1) (unit q.2)‖ ∂P.G.volumeG := by
    simp only [kernel_norm,integral_const_mul]
  refine (integrable_prod_iff hm).mpr ⟨?_,?_⟩
  · filter_upwards [ae_spectral P,hm.prodMk_left] with q hq hq'
    rw [← memLp_one_iff_integrable]
    refine ⟨hq',?_⟩
    have hu := (hb _ hq.1.2 _ hq.2.2).trans_lt hA
    rw [← eLpNorm_norm]
    simp only [kernel_norm]
    change eLpNorm (‖mass P f g q / radii q‖ • (fun x => ‖M x (unit q.1) (unit q.2)‖)) 1 _ < _
    rw [eLpNorm_const_smul,eLpNorm_norm]
    exact ENNReal.mul_lt_top (by finiteness) hu
  refine ((weighted_integrable P f g).norm.mul_const A.toReal).mono'
    hm.norm.integral_prod_right' ?_
  filter_upwards [ae_spectral P] with q hq
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),he]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hh : Measurable (fun x => M x (unit q.1) (unit q.2)) := by
    have he : (fun x => M x (unit q.1) (unit q.2)) =
        onRegion P M ∘ (fun x => (x,unit q.1,unit q.2)) :=
      funext fun x => (indicator_of_mem (show (x,unit q.1,unit q.2) ∈ region P from
        ⟨trivial,hq.1.2,hq.2.2⟩) (fun p => M p.1 p.2.1 p.2.2)).symm
    rw [he]
    exact h.borel.comp (measurable_id.prodMk measurable_const)
  rw [integral_norm_eq_lintegral_enorm hh.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_mono hA.ne (hb _ hq.1.2 _ hq.2.2)

theorem spatial_first (h : Admissible P M) :
    I P f g M = (normalization : ℂ)^2 * ∫ q, mass P f g q / radii q *
      (∫ x, oscillation P.G.u q x * M x (unit q.1) (unit q.2) ∂P.G.volumeG)
        ∂frequencies P := by
  rw [I,integral_prod _ (absolute P f g h)]
  simp only [kernel,integral_const_mul]

end Curvature.Initial.CompactPair
