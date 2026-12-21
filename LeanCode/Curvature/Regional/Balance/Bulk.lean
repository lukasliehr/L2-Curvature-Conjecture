import Curvature.Regional.Balance.Constants
import Curvature.Regional.Balance.Deformation
import Curvature.Regional.Balance.Trace
import Curvature.Regional.BulkMeasures

/-!
# One bulk estimate for all compact cuts of the comparison region

The trilinear estimate is applied on the full compact set. The cost
is an integrable nonnegative ambient function. Its restriction to
any compact cut therefore has the same upper bound without changing
either regional supremum.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional.Balance
open Registration
open Bel (ChartPoint ChartSpace Region)
open Angular (Sphere)
open Extension.Classical (Choices Setup ReferenceData)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool}

theorem numerical {C η M E F : ℝ} (hc : 1 ≤ C) (hη : η ∈ Ioc (0:ℝ) 1)
    (hm : 0 ≤ M) (he : M ≤ E) (hf : 0 ≤ F) :
    3/4 * C * η * M^2 +
      3 * (trConstant C * η * M * F + trConstant C * η^2 * E^2) ≤
      bulkConstant C * η * (E^2 + E*F) := by
  have ha := trConstant_nonneg hc
  have hC := zero_lt_one.trans_le hc
  have hE := hm.trans he
  have hη' := hη.1
  have h₀ : (3/4:ℝ) * C ≤ 3/2 * C := by linarith
  have h₁ : 3 * trConstant C ≤ 3 * √2 * trConstant C :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_sqrt.mpr (by norm_num))) ha
  have h₂ : η^2 ≤ η := by rw [sq]; exact mul_le_of_le_one_right hη'.le hη.2
  calc
    _ ≤ 3/4 * C * η * E^2 +
        3 * (trConstant C * η * E * F + trConstant C * η * E^2) := by gcongr
    _ = 3/4 * C * η * E^2 + 3 * trConstant C * η * (E^2 + E*F) := by ring
    _ ≤ 3/2 * C * η * (E^2 + E*F) + 3 * √2 * trConstant C * η * (E^2 + E*F) := by
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right h₀ hη'.le)
        (le_add_of_nonneg_right (mul_nonneg hE hf)) (sq_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hη'.le) (by positivity))
    _ = _ := by unfold bulkConstant; ring

variable {c : Choices} {s : Setup c} {d : ReferenceData s} {C η : ℝ}
    (Z : ReferenceSlab d terminal C η) {B : Region} (A : Chart Z.R B)

abbrev E := (energy Z.R (Z.R.C.metric.jetTensor 0) A.D).toReal
abbrev F := (flux Z.phases (Z.R.C.metric.jetTensor 0) A.D).toReal
abbrev size (p : Z.R.M) := length Z.R (Z.R.C.metric.jetTensor 0) p
abbrev amount := bulkConstant C * η * (E Z A ^ 2 + E Z A * F Z A)
def cost (p : Z.R.M) := 3/4 * C * η * size Z p ^ 2 +
  3 * |contraction Z.R (Z.R.C.metric.jetTensor 0) p|

theorem finite : energy Z.R (Z.R.C.metric.jetTensor 0) A.D +
    flux Z.phases (Z.R.C.metric.jetTensor 0) A.D < ⊤ :=
  (curvature_bound Z A.D).trans_lt ENNReal.ofReal_lt_top

theorem cost_nonneg (p : Z.R.M) : 0 ≤ cost Z p := by
  have := zero_lt_one.trans_le Z.bounds.constant
  have := Z.bounds.size.1
  unfold cost
  positivity

theorem integrable_cost : IntegrableOn (cost Z) A.D Z.R.dV := by
  have H := curvature_estimate Z A.compact
  have hs := (memLp_two_iff_integrable_sq H.mem.1).mp H.mem
  exact (hs.const_mul _).add (H.integrable.abs.const_mul _)

theorem divergence_le (hsmall : C * η ≤ 1/2) {z : ChartPoint} (hz : z ∈ B.O) :
    ‖B.Divergence (B.current B.P) z‖ ≤ cost Z (A.Y z) := by
  rw [A.deformation hz,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact add_le_add (le_trans (mul_le_mul_of_nonneg_left (acceleration_small Z hsmall (A.Y z))
    (by norm_num : (0:ℝ) ≤ 3)) (by unfold size; ring_nf; exact le_rfl)) le_rfl

theorem cost_integral : (∫ p in A.D, cost Z p ∂Z.R.dV) ≤ amount Z A := by
  have H := curvature_estimate Z A.compact
  have hs := (memLp_two_iff_integrable_sq H.mem.1).mp H.mem
  have hm := ENNReal.toReal_mono (ENNReal.add_lt_top.mp (finite Z A)).1.ne H.bulk_le_energy
  have hc := H.subset A.D Subset.rfl A.compact.measurableSet
  have hn := (continuousOn_univ.mp (curvature_continuous Z.R univ).norm).measurable
  unfold cost size
  rw [integral_add (hs.const_mul _) (H.integrable.abs.const_mul _),
    integral_const_mul,integral_const_mul,integral_square hn]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3))).trans
    (numerical Z.bounds.constant Z.bounds.size ENNReal.toReal_nonneg hm ENNReal.toReal_nonneg)

theorem bulk_le (hsmall : C * η ≤ 1/2) {K : Set ChartPoint}
    (hk : IsCompact K) (hs : K ⊆ B.omega) : |B.bulk K| ≤ amount Z A := by
  have ht := hs.trans B.omega_subset
  have hY : AEMeasurable A.Y (B.volumeMeasure.restrict K) :=
    (A.smooth.continuousOn.mono ht).aemeasurable hk.measurableSet
  have hsub : A.Y '' K ⊆ A.D := image_mono hs
  have hc : Integrable (cost Z) ((B.volumeMeasure.restrict K).map A.Y) := by
    rw [A.volume_map hk hs]
    exact (integrable_cost Z A).mono_set hsub
  have hb := ((Bel.Comparison.integrable B).2 K hs hk).1
  rw [Bel.Region.bulk,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hb.norm (hc.comp_aemeasurable hY) ?_).trans ?_)
  · filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    exact divergence_le Z A hsmall (ht hz)
  · refine (integral_map hY hc.aestronglyMeasurable).symm.trans_le ?_
    rw [A.volume_map hk hs]
    exact (setIntegral_mono_set (integrable_cost Z A)
      (.of_forall (cost_nonneg Z)) hsub.eventuallyLE).trans (cost_integral Z A)

end Curvature.Regional.Balance
