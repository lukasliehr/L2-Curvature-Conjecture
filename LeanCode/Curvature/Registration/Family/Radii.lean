import Curvature.Registration.Family.Physical.Vacuum
import Curvature.Registration.Family.Geometry.Constants
import Curvature.Registration.TerminalCover
import Curvature.Terminal.Cap

/-!
# Uniform choices for all physical windows

Theorem 125.13 (`st:a2-registered-family:windows`). First choose the
family constants from M alone. The common radius is then chosen
before both the physical input and the signed reference. The tests
use the original Borel volume on the whole terminal fibre.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Harmonic (X volumeMeasure)
open Green.LogLapse (dK R)
open Extension.Classical (Choices Setup ReferenceData)
open Terminal.Cap (Patch low cap_data)

universe u v w z

namespace FamilyParameters
variable (p : FamilyParameters)

def constants := p.familyConstants (TerminalCover.N p)

def threshold := min p.ηg (6*p.M)⁻¹

theorem threshold_mem : p.threshold ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min p.ηg_pos (inv_pos.mpr (by linarith [p.one_le])),
    (min_le_left _ _).trans (min_le_left _ _)⟩

theorem sizes {η : ℝ} (hη : η ∈ Ioc (0:ℝ) p.threshold) :
    η ∈ Ioc (0:ℝ) p.ηg ∧ p.constants.C' * η ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨hg,hc⟩ := le_min_iff.mp hη.2
  have hp : 0 < 6*p.M := by linarith [p.one_le]
  exact ⟨⟨hη.1,hg⟩,mul_pos hp hη.1,
    (mul_le_mul_of_nonneg_left hc hp.le).trans_eq (mul_inv_cancel₀ hp.ne')⟩

end FamilyParameters

namespace Family

local notation "S" => 𝓘(ℝ,X)
private theorem tests_borel {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [m : MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [T2Space Y] {g : BilinearField S Y} (hg : IsRiemannian S g) (k : BilinearField S Y) :
    let tests := fun [MeasurableSpace Y] [BorelSpace Y] =>
      (volumeRadius hg 1, eLpNorm (dK hg (Tensor.ofFormField k)) 2 (volumeMeasure hg) +
        eLpNorm (Green.LogLapse.K hg (Tensor.ofFormField k)) 4 (volumeMeasure hg)^2 +
        eLpNorm (R hg) 2 (volumeMeasure hg))
    tests = (letI : MeasurableSpace Y := borel Y
             letI : BorelSpace Y := ⟨rfl⟩
             tests) := by
  have he : m = borel Y := BorelSpace.measurable_eq
  subst m
  rfl

variable {c : Choices} (s : Setup c) {cStar Cext K v₀ η : ℝ}

attribute [local instance] Temporal.Space.leaf_countable

theorem terminal_tests (W : StripWindow K v₀) :
    ENNReal.ofReal v₀ ≤ volumeRadius (W.dev.datum W.b).metric 1 ∧
      low (W.dev.datum W.b) ≤ ENNReal.ofReal (11*K) := by
  have he := tests_borel (W.dev.space.slab.slice_metric W.b) (W.dev.space.spacelike W.b).k
  have hl := W.window.controlled.intrinsic _ W.right
  rw [W.dev.lowOrder_eq] at hl
  exact ⟨(W.window.curvature.bound _ W.right).2.trans_eq (congrArg Prod.fst he),
    (congrArg Prod.snd he).symm.trans_le hl⟩

theorem radii (hc : 0 < cStar) (hC : 1 ≤ Cext) (hK : 0 ≤ K) (hv : 0 < v₀)
    (hη : η ∈ Ioc (0:ℝ) 1) :
    ∃ r₁ ∈ Ioc (0:ℝ) 1, r₁ ≤ physicalRadius K hv η ∧
      ∀ W : StripWindow.{u,v,w,z} K v₀, W.r ≤ r₁ →
        ∀ q : W.Original W.b, ∃ (y : OpenPartialHomeomorph (W.Original W.b) X)
          (Z : ReferenceData s), Patch s cStar η (W.dev.datum W.b) q W.harmonicScale y Z := by
  obtain ⟨rₕ,hm,hu⟩ := cap_data.{z} s hc hC hK hv hη
  refine ⟨min (physicalRadius K hv η) rₕ,
    ⟨lt_min (physicalRadius_pos hK hv hη.1) hm.1,(min_le_right _ _).trans hm.2⟩,
    min_le_left _ _,?_⟩
  intro W hr q
  obtain ⟨hvol,hsize⟩ := terminal_tests W
  exact hu _ hvol hsize q _ W.harmonicScale_pos
    ((div_le_self W.scale.le (by norm_num : (1:ℝ) ≤ 4)).trans (hr.trans (min_le_right _ _)))

end Family
end Curvature.Registration
