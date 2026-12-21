import Curvature.Initial.Annulus.Preparation.Conversion
import Curvature.Sobolev.Embedding

/-!
# Both essential suprema and the finite Cartesian derivative bounds

Theorem 46.6 (`st:initial-defects:normalized-data:theorem`), part (2).
The Frobenius length of a matrix equals the original nine-entry
Euclidean length, including on the symmetric subspace.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Defects

open Parabolic.Graph (Field)
open Parabolic
open Extension.Classical (X Sym eSym Choices Setup Matrix3 matrixField entries entries_e classicalPartial)
open Preparation (sup)

theorem norm_entries (u : Sym) : ‖entries u.val‖ = ‖u‖ := by
  change _ = ‖u.val‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq,Extension.Classical.matrix_length_sq]

theorem sup_completed {g : Field} (hg : ContDiff ℝ ∞ g) :
    eLpNorm (α := NullMeasurableSpace X volume) (fun x => g x - 1) ⊤
        (volume : Measure X).completion = sup g := by
  have hc : Continuous (fun x => ‖g x - 1‖) := (hg.continuous.sub continuous_const).norm
  have he := eLpNorm_comp_measurePreserving (p := ⊤)
    (hc.aestronglyMeasurable (μ := volume))
    (measurePreserving_from_completion (volume : Measure X))
  rw [sup,← eLpNorm_norm,← eLpNorm_norm (f := fun x => g x - 1) (μ := volume)]
  exact he

theorem bounded_derivatives {g k : Field} (h : Graph.Data 1 g k) (m : ℕ) :
    ∃ B : ℝ, ∀ α : Weighted.JetIndex m, ∀ x : X,
      ‖classicalPartial α.val g x‖ + ‖classicalPartial α.val k x‖ ≤ B := by
  refine ⟨Graph.size m g k + ‖(1:Matrix3)‖,fun α x => ?_⟩
  have he := h.entry_le α.property x
  simp only [classicalPartial,← Mixed.derivs_axis]
  by_cases hz : α.val = 0
  · rw [hz,Graph.entry_zero] at he
    rw [hz,Mixed.derivs_zero,Mixed.derivs_zero]
    linarith [norm_sub_norm_le (g x) (1:Matrix3)]
  · rw [Graph.entry_nonzero _ _ hz] at he
    exact he.trans (le_add_of_nonneg_right (norm_nonneg _))

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

theorem physical_sup : sup D.h ≤ ENNReal.ofReal (p.W.C * D.d.η.toReal) := by
  rw [sup,← Sobolev.continuous_sup_eq_eLpNorm
    (show Continuous (fun x => D.h x - 1) from D.physical_smooth.1.continuous.sub continuous_const),
    ENNReal.ofReal_mul (zero_le_one.trans p.W.ge_one),ENNReal.ofReal_toReal D.d.finite.ne]
  refine le_trans (iSup_le fun x => ?_) D.physical.deviation
  refine le_iSup_of_le x (le_of_eq ?_)
  rw [← ofReal_norm,← ofReal_norm,← norm_entries]
  change ENNReal.ofReal ‖entries (D.w.g ((4:ℝ) • x)).val - 1‖ =
    ENNReal.ofReal ‖entries ((D.w.g ((4:ℝ) • x)).val - Extension.Classical.e)‖
  rw [map_sub,entries_e]

theorem auxiliary_sup : sup D.g ≤ ENNReal.ofReal (p.cut.size 0 * p.W.C * D.d.η.toReal) := by
  have hC := zero_le_one.trans p.W.ge_one
  have hχ := zero_le_one.trans p.cut.one_le
  rw [sup,← Sobolev.continuous_sup_eq_eLpNorm
    (show Continuous (fun x => D.g x - 1) from D.smooth_metric.continuous.sub continuous_const)]
  refine iSup_le fun x => ?_
  rw [CutoffInput.g,add_sub_cancel_left,← ofReal_norm,norm_smul,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (p.cut.pointwise 0 _)
    (Preparation.sup_bound D.physical_smooth.1 (by positivity) (physical_sup D) x)
    (norm_nonneg _) hχ)

def total (h g k : Field) :=
  sup h + sup g + cartesianNorm g k + Continuity.geometricNorm g k

def constant (p : Parameters S) (CD CH : ℝ) :=
  max (max 1 CD) ((1 + p.cut.size 0) * p.W.C + 2 * CH)

theorem constant_ge (p : Parameters S) (CD CH : ℝ) : 1 ≤ constant p CD CH :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem total_bound {CD CH : ℝ} {L : ℕ → ℝ} (hh : 1 ≤ CH)
    (H : Auxiliary.Result CD CH D.d.η.toReal L D.h D.l D.g D.k) :
    total D.h D.g D.k ≤ ENNReal.ofReal (constant p CD CH * D.d.η.toReal) := by
  refine (add_le_add (add_le_add (add_le_add (physical_sup D) (auxiliary_sup D))
    H.cartesian) H.geometric).trans ?_
  have hC := zero_le_one.trans p.W.ge_one
  have hχ := zero_le_one.trans p.cut.one_le
  have hH := zero_le_one.trans hh
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right
      (show (1 + p.cut.size 0) * p.W.C + 2 * CH ≤ constant p CD CH from le_max_right _ _)
      ENNReal.toReal_nonneg)

end Curvature.Initial.Annulus.Defects
