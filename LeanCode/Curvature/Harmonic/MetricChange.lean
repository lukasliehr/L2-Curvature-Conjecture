import Curvature.Harmonic.MetricChange.Pointwise
import Curvature.Harmonic.MetricChange.Norms

/-!
# Metric errors in changed Euclidean coordinates

`st:fd019-3:metric-change`. The open source of χ is D, and χ agrees
there with Y. Its inverse Z is smooth on the target Y(D). The same
constant works for all open sets and maps satisfying the hypotheses,
including the empty source. We give both the sum of the three ordered
L² norms and the square-sum H² conclusion with weak derivatives.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

open Extension.Ball.Density
open RicciCoordinates (Mat)

variable {L K : ℝ} {U : Set X} {g F : X → Mat 3} {Y : X → X}

def constant (L K : ℝ) : ℝ := integrationConstant L K (pointConstant K)

theorem constant_pos (hL : 1 ≤ L) (hK : 1 ≤ K) : 0 < constant L K :=
  integrationConstant_pos hL hK (pointConstant_pos hK)

/-- This form permits the caller to identify an existing coordinate
representative directly by its pullback to D. -/
theorem estimate_of_pull (hL : 1 ≤ L) (hK : 1 ≤ K) (h : Data U Y g K)
    (hU : U ⊆ ball 0 L) (χ : OpenPartialHomeomorph X X) (hD : χ.source ⊆ U)
    (hy : EqOn Y χ χ.source) (hF : ContDiffOn ℝ ∞ F χ.target)
    (hp : EqOn (F ∘ Y)
      (fun x => ((jac Y x)⁻¹)ᵀ * error g Y x * (jac Y x)⁻¹) χ.source)
    (hm : errorSize U (error g Y) Y < ⊤) :
    targetSize χ.target F ≤ ENNReal.ofReal (constant L K) * errorSize U (error g Y) Y :=
  integrate_bound hL hK (pointConstant_pos hK) h hU χ hD hy hF hm
    (pointwise_of_pull hK h hD hy hF hp hm)

theorem estimate (hL : 1 ≤ L) (hK : 1 ≤ K) (h : Data U Y g K)
    (hU : U ⊆ ball 0 L) (χ : OpenPartialHomeomorph X X) (hD : χ.source ⊆ U)
    (hy : EqOn Y χ χ.source) (hz : ContDiffOn ℝ ∞ χ.symm χ.target)
    (hm : errorSize U (error g Y) Y < ⊤) :
    targetSize χ.target (changed g χ.symm - 1) ≤
      ENNReal.ofReal (constant L K) * errorSize U (error g Y) Y :=
  estimate_of_pull hL hK h hU χ hD hy (h.smooth_changed hD hz) (h.pull_error hD hy hz) hm

/-- All four bounds may be supplied separately with the same K. -/
theorem metric_change (hL : 1 ≤ L) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set X} {Y : X → X} {g : X → Mat 3},
      Data U Y g K → U ⊆ ball 0 L → ∀ χ : OpenPartialHomeomorph X X,
      χ.source ⊆ U → EqOn Y χ χ.source → ContDiffOn ℝ ∞ χ.symm χ.target →
      errorSize U (error g Y) Y < ⊤ →
      targetSize χ.target (changed g χ.symm - 1) ≤ ENNReal.ofReal C * errorSize U (error g Y) Y :=
  ⟨_, constant_pos hL hK, fun h hU => estimate hL hK h hU⟩

/-- The original sum hypothesis of `st:fd019-3:metric-change`, with the
ordered square-sum norm from the atlas conventions and the certificate
that the classical arrays on Y(D) are weak derivatives. -/
theorem metric_change_of_sum (hL : 1 ≤ L) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set X} {Y : X → X} {g : X → Mat 3},
      IsOpen U → U ⊆ ball 0 L → ContDiffOn ℝ ∞ Y U → ContDiffOn ℝ ∞ g U →
      (∀ x ∈ U, (fderiv ℝ Y x).IsInvertible) →
      (⨆ x ∈ U, ‖fderiv ℝ Y x‖ₑ) + (⨆ x ∈ U, ‖(fderiv ℝ Y x).inverse‖ₑ) +
        eLpNorm (D₁ (jac Y)) 4 (volume.restrict U) + eLpNorm (D₂ (jac Y)) 2 (volume.restrict U)
        ≤ ENNReal.ofReal K →
      ∀ χ : OpenPartialHomeomorph X X,
      χ.source ⊆ U → EqOn Y χ χ.source → ContDiffOn ℝ ∞ χ.symm χ.target →
      errorSize U (error g Y) Y < ⊤ →
      let F := changed g χ.symm - 1
      OrderedData ⟨χ.target,χ.open_target⟩ 2 2 F (D₁ F) (D₂ F) ∧
        eLpNorm F ⊤ (volume.restrict χ.target) + LimitNotation.hSize χ.target 2 F ≤
          ENNReal.ofReal C * errorSize U (error g Y) Y := by
  refine ⟨constant L K, constant_pos hL hK, ?_⟩
  intro U Y g ho hU hY hg hi hb χ hD hy hz hm F
  have h := Data.of_sum ho hY hg hi hK hb
  have hF := h.smooth_changed hD hz
  have he := estimate hL hK h hU χ hD hy hz hm
  have ht := he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm)
  refine ⟨target_ordered χ.open_target hF ht, ?_⟩
  rw [targetSize_eq_ordered χ.open_target] at he
  exact (add_le_add le_rfl (hSize_le_orderedSize χ.open_target hF)).trans he

end Curvature.Harmonic.MetricChange
