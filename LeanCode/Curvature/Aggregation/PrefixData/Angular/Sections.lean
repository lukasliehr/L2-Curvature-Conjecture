import Curvature.Aggregation.PrefixData.Angular.FirstOrder
import Curvature.Aggregation.PrefixHeat.CutEstimates
import Curvature.Aggregation.Single.Turns

/-!
# The section bounds of a selected prefix

For `st:fd147-3:rays`. On every section, also at the two caps, the `L²(dA_t)` norms of `∇_PN` and
`∇_NN` follow from the one of the full slice derivative of the normal, and those of `f_p` and its
full spatial gradient from the cut estimates and the symbol row at the power zero.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C.toDomainChoices X} {κ : IndividualCaps C}

/-- The section sum of `∇_PN` and `∇_NN` is at most `2C_σ η`. -/
theorem Recorded.normals (T : Recorded X D κ) (θ : Sphere) (v : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 X.S) :
    eLpNorm (fun x => screenTurnLength X.phase θ (t,x)) 2 (PhaseSlab.sectionArea X.phase t v θ) +
      eLpNorm (fun x => normalTurnLength X.phase θ (t,x)) 2
        (PhaseSlab.sectionArea X.phase t v θ) ≤
          ENNReal.ofReal (2 * C.tests.sym * X.record.q.η) := by
  have hη : 0 ≤ X.record.q.η := (Domain.size_mem (X := X)).1.le
  have hs := C.tests.sym_pos.le
  have h₁ := T.symbols.normal θ t ht v
  have e (x : Space) : PhaseSlab.size X.T.slab (t,x) (two (turnForm X.opticalSlab (t,x) θ)) ^ 2 =
      screenTurnLength X.phase θ (t,x) ^ 2 + normalTurnLength X.phase θ (t,x) ^ 2 :=
    Single.fullTurn_sq X.phase θ (p := (t,x)) ht
  have h₂ : eLpNorm (fun x => screenTurnLength X.phase θ (t,x)) 2
      (PhaseSlab.sectionArea X.phase t v θ) ≤ ENNReal.ofReal (C.tests.sym * X.record.q.η) := by
    refine (eLpNorm_mono_real (g := fun x => PhaseSlab.size X.T.slab (t,x)
      (two (turnForm X.opticalSlab (t,x) θ))) fun x => ?_).trans h₁
    refine abs_le_of_sq_le_sq ?_ (PhaseSlab.size_nonneg _ _)
    rw [e x]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₃ : eLpNorm (fun x => normalTurnLength X.phase θ (t,x)) 2
      (PhaseSlab.sectionArea X.phase t v θ) ≤ ENNReal.ofReal (C.tests.sym * X.record.q.η) := by
    refine (eLpNorm_mono_real (g := fun x => PhaseSlab.size X.T.slab (t,x)
      (two (turnForm X.opticalSlab (t,x) θ))) fun x => ?_).trans h₁
    refine abs_le_of_sq_le_sq ?_ (PhaseSlab.size_nonneg _ _)
    rw [e x]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine (add_le_add h₂ h₃).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

/-- The size `e_r` as a quotient. -/
theorem Base.e_eq {C : BaseChoices p} {μ : Multipliers C.low} (X : Base.{u} C μ ε) (r : ℕ) :
    X.e r = X.record.q.η / 64 ^ r := by
  rw [Base.e,one_div,inv_pow]
  rfl

/-- The section norm of the full spatial gradient of `f_r` is at most `C_a e_r`, by the row of the
records at the power zero. -/
theorem Recorded.gradients (T : Recorded X D κ) (r : ℕ) (θ : Sphere) (v : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 X.S) :
    eLpNorm (fun x => gradientLength X.T.slab (fun q => X.f r q θ) (t,x)) 2
      (PhaseSlab.sectionArea X.phase t v θ) ≤ ENNReal.ofReal (C.tests.weight 0 * X.e r) := by
  have h₁ := T.symbols.weight r θ t ht v
  rw [X.e_eq]
  have e : (fun q : Event => X.phase.b q θ ^ (0:ℝ) *
      (C.χ₀ q.2 * PhaseSlab.tau X.phase q θ * (X.phase.b q θ - 1) ^ r)) = fun q => X.f r q θ :=
    funext fun q => by
      rw [Real.rpow_zero,one_mul]
      rfl
  refine le_trans (le_of_eq ?_) h₁
  exact congrArg (fun f => eLpNorm (fun x => gradientLength X.T.slab f (t,x)) 2
    (PhaseSlab.sectionArea X.phase t v θ)) e.symm

/-- The section sums of `f_r` and its full spatial gradient, with the constant `a` of the cut
estimates on one of the two signed prefixes. -/
theorem Recorded.weights (T : Recorded X D κ) {K a : ℝ} {hK : 1 ≤ K} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ.caps) X.S X.record.q.η}
    (hZ : X.IsSigned D.labels.toLabelCharts hK κ.system σ Z) (ha : 0 ≤ a) (E : Z.CutEstimates a)
    (r : ℕ) (θ : Sphere) (v : ℝ) {t : ℝ} (ht : t ∈ Icc 0 X.S) :
    eLpNorm (fun x => X.f r (t,x) θ) 2 (PhaseSlab.sectionArea X.phase t v θ) +
      eLpNorm (fun x => gradientLength X.T.slab (fun q => X.f r q θ) (t,x)) 2
        (PhaseSlab.sectionArea X.phase t v θ) ≤
          ENNReal.ofReal ((a + C.tests.weight 0) * X.e r) := by
  have he : 0 ≤ X.e r := (Z.e_pos r).le
  have hw := (C.tests.weight_pos 0 C.tests.zero_mem).le
  have h₁ : eLpNorm (fun x => X.f r (t,x) θ) 2 (PhaseSlab.sectionArea X.phase t v θ) ≤
      ENNReal.ofReal (a * X.e r) := by
    have e : eLpNorm (fun x => X.f r (t,x) θ) 2 (PhaseSlab.sectionArea X.phase t v θ) =
        eLpNorm (fun x => Z.f r (t,x) θ) 2 (Z.area t v θ) := by
      rw [hZ.area_eq ht v θ]
      exact congrArg (eLpNorm · 2 _) (funext fun x =>
        ((hZ.symbols (q := (t,x)) ht θ).2.2 r).symm)
    rw [e]
    refine le_trans (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 X.S) =>
      eLpNorm (fun x => Z.f r (t,x) θ) 2 (Z.area t v θ)) t ht) ?_
    exact (le_add_self.trans le_self_add).trans (E.value r v θ)
  refine (add_le_add h₁ (T.gradients r θ v ht)).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg ha he) (mul_nonneg hw he),add_mul]

end Curvature.Aggregation.PrefixData
