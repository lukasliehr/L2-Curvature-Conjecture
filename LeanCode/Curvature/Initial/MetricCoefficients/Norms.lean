import Curvature.Initial.MetricCoefficients.Contraction

/-!
# Extended metric L² norms of scalar, one- and two-slot arrays

The comparison in `st:fm091-1:metric-coefficients` is first proved
for nonnegative integrals. In particular it remains valid at infinity.
The density is the same Cartesian density in all three orders.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.MetricCoefficients
open Parabolic.Graph (Field)
open Inversion (X G η n₁)
open RicciCoordinates (Mat form)
open Sobolev (classicalGradient Gradient)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} (hg : Inversion.Metric g) (hη : η g ≤ 1/2)

def scalarNorm (g : Field) (F : X → ℂ) := eLpNorm F 2 (Continuity.dV g)

def oneNorm (g : Field) (F : X → One) :=
  eLpNorm (fun x => √(pair (G g x) (F x) (F x)).re) 2 (Continuity.dV g)

def twoNorm (g : Field) (F : X → Two) :=
  eLpNorm (fun x => √(pair₂ (G g x) (F x)).re) 2 (Continuity.dV g)

def Compared (k : ℕ) (u v : ℝ≥0∞) : Prop :=
  ENNReal.ofReal (lower k) * u ≤ v ∧ v ≤ ENNReal.ofReal (upper k) * u

theorem Compared.finite_iff {k : ℕ} {u v : ℝ≥0∞} (h : Compared k u v) :
    v < ⊤ ↔ u < ⊤ := by
  refine ⟨fun hv => ?_,fun hu => h.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)⟩
  by_contra! hu
  rw [top_le_iff] at hu
  have he := h.1.trans_lt hv
  rw [hu,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lower_pos k)).ne'] at he
  exact lt_irrefl _ he

private theorem square {Y : Type*} [NormedAddCommGroup Y] (F : X → Y) (μ : Measure X) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := F) (μ := μ) (p := 2) two_ne_zero

include hg hη

private theorem compare {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (k : ℕ) (F : X → Y) (V : X → Z)
    (h : ∀ x, (1/2:ℝ)^k * ‖F x‖^2 ≤ ‖V x‖^2 ∧ ‖V x‖^2 ≤ (3/2:ℝ)^k * ‖F x‖^2) :
    Compared k (eLpNorm F 2 volume) (eLpNorm V 2 (Continuity.dV g)) := by
  have hm : Measurable fun x => ENNReal.ofReal (J g x) :=
    hg.smooth.continuous.matrix_det.sqrt.measurable.ennreal_ofReal
  have he : eLpNorm V 2 (Continuity.dV g)^2 =
      ∫⁻ x, ENNReal.ofReal (J g x) * ‖V x‖ₑ^2 := by
    rw [square]
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable volume hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top) _
  constructor
  · apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [he,mul_pow,← ENNReal.ofReal_pow (lower_pos k).le,square,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (show 0 ≤ J g x from Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [lower,Real.sq_sqrt (by positivity),mul_comm ((1/2:ℝ)^k),mul_assoc]
    exact mul_le_mul (density hg hη x).1 (h x).1 (by positivity) (Real.sqrt_nonneg _)
  · apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [he,mul_pow,← ENNReal.ofReal_pow (upper_pos k).le,square,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (show 0 ≤ J g x from Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [upper,Real.sq_sqrt (by positivity),mul_comm ((3/2:ℝ)^k),mul_assoc]
    exact mul_le_mul (density hg hη x).2 (h x).2 (by positivity) (Real.sqrt_nonneg _)

theorem scalar_comparison (F : X → ℂ) : Compared 0 (eLpNorm F 2 volume) (scalarNorm g F) :=
  compare hg hη 0 F F (by simp)

theorem one_comparison (F : X → One) : Compared 1 (eLpNorm F 2 volume) (oneNorm g F) := by
  refine compare hg hη 1 F (fun x => √(pair (G g x) (F x) (F x)).re) fun x => ?_
  have h := one_bounds hg hη x (F x)
  rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (le_trans (by positivity) h.1),pow_one,pow_one]
  exact h

theorem two_comparison (F : X → Two) : Compared 2 (eLpNorm F 2 volume) (twoNorm g F) := by
  refine compare hg hη 2 F (fun x => √(pair₂ (G g x) (F x)).re) fun x => ?_
  have h := two_bounds hg hη x (F x)
  rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (le_trans (by positivity) h.1)]
  exact h

theorem scalar_iff {F : X → ℂ} (hF : AEStronglyMeasurable F volume) :
    scalarNorm g F < ⊤ ↔ MemLp F 2 volume :=
  (scalar_comparison hg hη F).finite_iff.trans ⟨fun ht => ⟨hF,ht⟩,fun h => h.2⟩

theorem one_iff {F : X → One} (hF : AEStronglyMeasurable F volume) :
    oneNorm g F < ⊤ ↔ MemLp F 2 volume :=
  (one_comparison hg hη F).finite_iff.trans ⟨fun ht => ⟨hF,ht⟩,fun h => h.2⟩

theorem two_iff {F : X → Two} (hF : AEStronglyMeasurable F volume) :
    twoNorm g F < ⊤ ↔ MemLp F 2 volume :=
  (two_comparison hg hη F).finite_iff.trans ⟨fun ht => ⟨hF,ht⟩,fun h => h.2⟩

end Curvature.Initial.MetricCoefficients
