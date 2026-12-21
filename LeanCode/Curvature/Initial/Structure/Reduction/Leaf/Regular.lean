import Curvature.Initial.Structure.Reduction.Leaf.Ambient
import Curvature.Initial.Structure.Reduction.Leaf.Extension

/-!
# Smoothness of the one-form restricted to a level
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Atlas
variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false


variable (T : Tensor.Field V M 0 2) (s : ℝ) (Z : TangentField V M)

def testOneForm :
    letI := (D.embedded s).charted
    Tensor.Field Plane (level U u s) 0 1 :=
  letI := (D.embedded s).charted
  fun x => (Tensor.oneFormEquiv _).symm (((twoSlots T x.val).flip (Z x.val)).comp
    (D.incl s x).toLinearMap)

theorem oneForm_test (x : level U u s) :
    letI := (D.embedded s).charted
    ∀ v, Tensor.oneFormEquiv _ (D.testOneForm T s Z x) v =
      twoSlots T x.val (D.incl s x v) (Z x.val) := by
  letI := (D.embedded s).charted
  intro v
  rw [testOneForm,LinearEquiv.apply_symm_apply]
  rfl

theorem oneForm_value {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (F : Tensor E 0 1) (v : Fin 1 → E) :
    Optical.value F v = Tensor.oneFormEquiv _ F (v 0) := by
  rw [← Tensor.insert_oneForm,← Optical.value_scalar _ Fin.elim0,Optical.value_insert]
  exact congrArg (Optical.value F) (by funext i; fin_cases i; rfl)

theorem testOneForm_smooth (hT : Tensor.RegularOn (finBasis ℝ V) ∞ T U)
    (hZ : SmoothOn Z U) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    Tensor.RegularOn (finBasis ℝ Plane) ∞ (D.testOneForm T s Z) univ := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  apply Optical.regular_of_values _ isOpen_univ
  intro W ho _ Y hY x hx
  obtain ⟨O,X,hO,hm,hu,hX,he⟩ := D.extend_test s x W ho hx (Y 0) (hY 0)
  have hc := (smooth_test_pair hO (Optical.regular_mono hT hu) hX
    (hZ.mono hu)).contMDiffAt (hO.mem_nhds hm)
  apply ContMDiffAt.contMDiffWithinAt
  refine (hc.comp x ((D.embedded s).inclusion_smooth x)).congr_of_eventuallyEq ?_
  filter_upwards [he] with q hq
  letI := tangent_finite J q
  rw [oneForm_value,D.oneForm_test,hq]
  rfl

end Curvature.Initial.LocalLevels.Data
