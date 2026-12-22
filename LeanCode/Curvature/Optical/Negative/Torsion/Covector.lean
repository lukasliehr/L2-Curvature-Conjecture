import Curvature.Optical.Negative.Torsion.Bracket
import Curvature.Geometry.OpticalCurvature.Ricci

/-!
# The outgoing curvature covector

For `st:fd109-2:outgoing-torsion`, β evaluates the curvature with
the output lowered into the B slot. The action of a screen two-form
on a covector contracts its second slot with the screen metric dual.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Tensor (oneFormEquiv)

namespace ScreenField

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M}

local notation "I" => 𝓘(ℝ,E)

def dot (F : Tensor.Field E M 0 2) (w : Tensor.Field E M 0 1) : Tensor.Field E M 0 1 :=
  s.projectForm fun p =>
    letI := tangent_finite I p
    (oneFormEquiv _).symm ((bilinear (F p)).flip (s.sharp w p))

theorem dot_apply (F : Tensor.Field E M 0 2) (w : Tensor.Field E M 0 1)
    (x : (s.fibre p).plane) :
    letI := tangent_finite I p
    oneFormEquiv _ (s.dot F w p) x.val = bilinear (F p) x.val (s.sharp w p) := by
  letI := tangent_finite I p
  rw [dot, s.projectForm_one, LinearMap.comp_apply, Screen.proj_eq _ x.property,
    LinearEquiv.apply_symm_apply]
  rfl

theorem dot_dual (hp : p ∈ U) (F : Tensor.Field E M 0 2) (w : Tensor.Field E M 0 1)
    (x : (s.fibre p).plane) :
    letI := tangent_finite I p
    oneFormEquiv _ (s.dot F w p) x.val =
      oneFormEquiv _ (w p) ((s.fibre p).sharpLeft (F p) x.val) := by
  letI := tangent_finite I p
  let y : (s.fibre p).plane := ⟨_,s.sharp_mem hp w⟩
  let z : (s.fibre p).plane := ⟨_,(s.validAt hp).sharpLeft_mem (F p) x.val⟩
  rw [s.dot_apply, ← (s.fibre p).sharpLeft_pair (F p) x.val y, ← s.sharp_pair w z]
  exact hg.symm p _ _

theorem isForm_dot {F : Tensor.Field E M 0 2} {w : Tensor.Field E M 0 1}
    (hF : s.IsForm b F) (hw : s.IsForm b w) : s.IsForm b (s.dot F w) := by
  apply s.isForm_project
  apply regular_of_values b s.isOpen
  intro W ho hW X hX
  let Y : Fin 2 → TangentField E M := ![X 0,s.sharp w]
  have hY (i) : SmoothOn (Y i) W := by
    fin_cases i
    · exact hX 0
    · exact (s.isVector_sharp hw.1).1.mono hW
  refine (smooth_value ho (regular_mono hF.1 hW) hY).congr ?_
  intro p _
  letI := tangent_finite I p
  rw [value_one, LinearEquiv.apply_symm_apply, value_two]
  rfl

end ScreenField

namespace Negative
open NormalFoliation

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

def beta : Tensor.Field (ℝ × E) (I × M) 0 1 :=
  f.screen.projectForm fun p => (oneFormEquiv _).symm
    ((1/2 : ℝ) • (a.smooth.flat p (f.B p)).comp
      (a.smooth.ricciEndomorphism p (f.L p) (f.L p)).toLinearMap)

theorem beta_apply (x : (f.screen.fibre p).plane) :
    oneFormEquiv _ (f.beta p) x.val = a.smooth.four p x.val (f.L p) (f.B p) (f.L p) / 2 := by
  rw [beta, f.screen.projectForm_one, LinearMap.comp_apply, Screen.proj_eq _ x.property,
    LinearEquiv.apply_symm_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    a.smooth.flat_apply, a.metric_symm, smul_eq_mul]
  change 1 / 2 * a.metric p (a.smooth.ricciEndomorphism p (f.L p) (f.L p) x.val) (f.B p) = _
  rw [a.smooth.ricciEndomorphism_pair]
  ring

theorem isForm_beta (b : Basis ι ℝ (ℝ × E)) : f.screen.IsForm b f.beta := by
  apply f.screen.isForm_project
  apply regular_of_values b f.isOpen
  intro W ho hw X hX
  let Y : Fin 4 → TangentField (ℝ × E) (I × M) := ![X 0,f.L,f.B,f.L]
  have hY (i) : SmoothOn (Y i) W := by
    fin_cases i
    · exact hX 0
    · exact f.phase.smooth_L.mono hw
    · exact f.phase.smooth_Lbar.mono hw
    · exact f.phase.smooth_L.mono hw
  have H := smooth_value ho (regular_mono (a.smooth.smooth_curvatureTensor b) (subset_univ W)) hY
  refine ((contMDiffOn_const (c := (1/2:ℝ))).mul H).congr ?_
  intro p _
  letI := tangent_finite A p
  rw [value_one, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    a.smooth.flat_apply, a.metric_symm, smul_eq_mul, Pi.mul_apply, value, a.smooth.curvatureTensor_apply]
  exact congrArg ((1/2:ℝ) * ·) (a.smooth.ricciEndomorphism_pair (p := p) (X 0 p) (f.L p) (f.B p) (f.L p))

end Negative
end Curvature.Optical
