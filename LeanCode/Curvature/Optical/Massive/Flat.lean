import Curvature.Optical.Massive.Flat.Operator
import Curvature.Optical.Massive.Rows.Distribution

/-!
# Flat shifts of the massive blocks

Lemma `st:fd110-1:flat`. For each Clifford block, including its
differentiated version, `shift` is the surjective linear isometry at
arbitrary real orders. The test formula identifies both signs on
arbitrary inputs. On a smooth representative this is the ordinary
constant-coefficient expression.
-/

open Filter MeasureTheory
open scoped ENNReal Real SchwartzMap ContDiff
noncomputable section

namespace Curvature.Optical.Massive.Flat

open Sharp (X)
open Sobolev Sobolev.VectorDistribution

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {D : Block W} (h : D.Clifford) (a : ℝ) {l : ℝ} (hl : l = 1 ∨ l = -1)
include h hl

theorem shift_test (u : Hs (a+1) 2 W) (φ : Test 2 ℂ) :
    (complexInjection a (shift h a hl u)).val φ =
      (∑ i, D.row i (-(complexInjection (a+1) u).val (testD [axis i] φ))) +
      (Complex.I * l) • (complexInjection (a+1) u).val φ := by
  rw [shift_apply, operator_apply]
  simp only [Fin.sum_univ_two, map_add, map_smul, Submodule.coe_add,
    Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, matrix_test, derivative_test]
  simp only [complexInjection_apply, Hs.action_lower]

theorem shift_dist (u : Hs (a+1) 2 W) (v : L1Loc 2 ℂ W)
    (hv : L1Loc.injection v = complexInjection (a+1) u) :
    complexInjection a (shift h a hl u) =
      (∑ i, post (D.row i) (weakAxisL i v)) + (Complex.I * l) • L1Loc.injection v := by
  refine Subtype.ext (funext fun φ => ?_)
  rw [shift_test, ← hv]
  simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply]
  rfl

end

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {D : Block W} (h : D.Clifford)
    (a : ℝ) {l : ℝ} (hl : l = 1 ∨ l = -1)
include h hl

theorem shift_smooth (u : 𝓢(X,W)) (φ : Test 2 ℂ) :
    (complexInjection a (shift h a hl (Hs.ofSchwartz (a+1) u))).val φ =
      (∑ i, D.row i (∫ x, φ x • fderiv ℝ u x (axis i))) +
        (Complex.I * l) • (∫ x, φ x • u x) := by
  have he : L1Loc.injection (L1Loc.ofFunction ℂ
      (u.continuous.locallyIntegrable (μ := volume))) =
      complexInjection (a+1) (Hs.ofSchwartz (a+1) u) := by
    refine Subtype.ext (funext fun ψ => ?_)
    rw [L1Loc.injection_ofFunction, complexInjection_apply, Hs.action_ofSchwartz]
    rfl
  rw [shift_dist h a hl _ _ he]
  simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, post_apply, L1Loc.injection_ofFunction]
  rw [← weakAxis_smooth 0 (u.smooth ⊤), ← weakAxis_smooth 1 (u.smooth ⊤)]
  rfl

end Curvature.Optical.Massive.Flat
