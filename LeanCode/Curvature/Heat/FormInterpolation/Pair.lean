import Curvature.Heat.FormInterpolation.Range

/-!
# Equality of the two K-functionals

Use the square-root isometry on the form endpoint. The discrepancy
and the norm in each candidate for the infimum are preserved exactly.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Heat.ClosedForm

open Interpolation
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (F : ClosedForm H V)

/-- The interpolation couple with the original form domain. -/
def pair := inclusion F.iota.toLinearMap F.injective

theorem mem_pair (x : H) : x ∈ F.pair.total := Pair.mem_inclusion _ x

theorem interpolation_K (r : ℝ) (x : H) :
    F.pair.K r x = (Scale.pair F.resolvent_positiveContraction F.resolvent_injective).K r x := by
  let P := Scale.pair F.resolvent_positiveContraction F.resolvent_injective
  by_cases hr : 0 < r
  · apply le_antisymm
    · apply P.le_K hr (Scale.mem_total _ _ x)
      intro u v he
      change u + F.halfPower v = x at he
      have hh := F.pair.K_le hr (x := u) (y := F.formEquiv v)
        (u := x) (show u + F.iota (F.formEquiv v) = x from by rw [F.iota_formEquiv,he])
      simpa only [Pair.cost,LinearIsometryEquiv.norm_map] using hh
    · apply F.pair.le_K hr (F.mem_pair x)
      intro u v he
      change u + F.iota v = x at he
      have hh := P.K_le hr (x := u) (y := F.formEquiv.symm v)
        (u := x) (show u + F.halfPower (F.formEquiv.symm v) = x from by rw [F.halfPower_symm,he])
      simpa only [Pair.cost,LinearIsometryEquiv.norm_map] using hh
  · simp [Pair.K,hr]

theorem interpolation_size_eq (s : ℝ) (x : H) :
    F.pair.size s x =
      (Scale.pair F.resolvent_positiveContraction F.resolvent_injective).size s x := by
  apply congrArg (fun f : ℝ → ℝ≥0∞ => eLpNorm f 2 logMeasure)
  funext r
  rw [Pair.weighted,Pair.weighted,F.interpolation_K]

theorem interpolation_finite_eq (s : ℝ) :
    F.pair.finite s = (Scale.pair F.resolvent_positiveContraction F.resolvent_injective).finite s := by
  apply SetLike.ext
  intro x
  rw [Pair.mem_finite,Pair.mem_finite,and_iff_right (F.mem_pair x),
    and_iff_right (Scale.mem_total _ _ x),F.interpolation_size_eq]

end Curvature.Heat.ClosedForm
