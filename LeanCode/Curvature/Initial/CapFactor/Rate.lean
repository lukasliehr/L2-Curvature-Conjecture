import Curvature.Initial.CapFactor.Lead
import Curvature.Initial.CapAmplitude
import Curvature.Initial.CapDerivative

/-!
# Controlling the three phase terms and the differentiated amplitude
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

open Differentiate (integrand radial_mem radial_support)

def rateCost (C₁ c C₀ K Cco : ℝ) :=
  CapAmplitude.cost C₁ Cco + 48 * leadCost C₀ c C₁ K

theorem rateCost_pos {C₁ c C₀ : ℝ} (hC : 1 ≤ C₁) (hc : 1 ≤ c) (h₀ : 0 < C₀)
    (hk : 1 ≤ K) (hco : 0 < Cco) : 0 < rateCost C₁ c C₀ K Cco :=
  add_pos_of_pos_of_nonneg (CapAmplitude.cost_pos hC hco)
    (mul_nonneg (by norm_num) (leadCost_nonneg h₀ hc hC hk))

theorem measurable_T {p : Seed} {v : Amplitude} {u : Space → ℂ}
    (hp : Measurable p) (hv : Measurable v) (hu : Measurable u) :
    Measurable (Differentiate.T p v u) := by
  let L := fun z : Space × Space => (z.1,unit z.2)
  have hl : Measurable L := measurable_fst.prodMk (Differentiate.unit_measurable.comp measurable_snd)
  have hr : Measurable (fun z : Space × Space => (‖z.2‖ : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_snd.norm
  have ht := Complex.measurable_ofReal.comp (hp.comp hl)
  have he : Measurable (fun z : Space × Space => integrand p v u z.1 z.2) :=
    Measurable.ite ((measurableSet_singleton (0:Space)).preimage measurable_snd)
      (measurable_const (a := (0:ℂ)))
      (((((measurable_const (a := Complex.I)).mul hr).mul ht).cexp.mul
        (hv.comp hl)).mul (hu.comp measurable_snd))
  exact (measurable_const (a := normalization)).fun_smul
    he.stronglyMeasurable.integral_prod_right'.measurable

def total (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (f : s.inputs) (x : Space) :=
  ∑ j, ‖wave P s b f j x‖

variable (h : Data P s t b D E K Cco cT A) (f : s.inputs)
include h

theorem Data.wave_measurable (j : Fin 3) : Measurable (wave P s b f j) :=
  measurable_T P.phase_smooth.continuous.measurable (h.leading_continuous j).measurable
    (radial_measurable s f)

theorem Data.total_bound : eLpNorm (total P s b f) 2 volume ≤
    ENNReal.ofReal (3 * leadCost P.caps.C₀ P.caps.c P.C₁ K * P.caps.Λ * D) * ‖f.val‖ₑ := by
  let W := fun j x => ‖wave P s b f j x‖
  have ht : total P s b f = ∑ j, W j := by funext x; rw [Finset.sum_apply]; rfl
  rw [ht]
  refine (eLpNorm_sum_le (f := W) (fun i _ => (h.wave_measurable f i).norm.aestronglyMeasurable)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  unfold W
  simp only [eLpNorm_norm]
  refine (Finset.sum_le_sum (fun j _ => h.lead f j)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  push_cast
  ring

theorem Data.rate_le (x : Space) :
    ‖rate P s b A f x‖ ≤ ‖normalization • s.T P.G (amplitude P s b A) f x‖ +
      (16 * P.caps.scale) * total P s b f x := by
  rw [h.rate_eq f x]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg P.caps.scale_pos.le,mul_comm (16:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ?_) P.caps.scale_pos.le
  rw [total,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.coefficient_bound x j) (norm_nonneg _)

theorem Data.rate_bound : eLpNorm (rate P s b A f) 2 volume ≤
    ENNReal.ofReal (rateCost P.C₁ P.caps.c P.caps.C₀ K Cco * P.caps.Λ * P.caps.scale * D) *
      ‖f.val‖ₑ := by
  let U := normalization • s.T P.G (amplitude P s b A) f
  let W := total P s b f
  have hu : AEStronglyMeasurable (fun x => ‖U x‖) volume :=
    ((s.T_measurable P.G (CapAmplitude.bounded h) f).aestronglyMeasurable.const_smul
      normalization).norm
  have hw : AEStronglyMeasurable W volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (h.wave_measurable f j).norm.aestronglyMeasurable
  have hs := P.caps.scale_pos
  have hΛ := P.caps.Λ_pos
  have hd := zero_lt_one.trans_le h.size
  have ha := CapAmplitude.cost_pos P.C₁_ge h.positive
  have hl := leadCost_nonneg P.caps.C₀_pos P.caps.radius P.C₁_ge h.one
  have hh := eLpNorm_add_le hu (hw.const_smul (16 * P.caps.scale))
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine (eLpNorm_mono_real (fun x => h.rate_le f x)).trans ?_
  refine hh.trans ?_
  rw [eLpNorm_norm,eLpNorm_const_smul (16 * P.caps.scale) W,Real.enorm_of_nonneg (by positivity : 0 ≤ 16 * P.caps.scale)]
  refine (add_le_add (CapAmplitude.estimate h f) (mul_le_mul_right (h.total_bound f) _)).trans_eq ?_
  rw [← mul_assoc,← add_mul,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold rateCost
  congr 2
  ring

end Curvature.Initial.CapFactor
