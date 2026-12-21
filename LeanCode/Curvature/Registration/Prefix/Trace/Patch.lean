import Curvature.Registration.Family.Caps
import Curvature.Registration.Family.Member.Scaling
import Curvature.Registration.Family.Energy.Input
import Curvature.Registration.Family

/-!
# Transport to the original lower fibre

Lemma 130.14 (`jet:trace`), Step 2. Restrict on the actual graph
and then enlarge the physical image to the transported patch. Each
patch has compact closure in a larger harmonic coordinate domain.
The estimates here do not assume any global higher-order norm is
finite.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Model)
open SpatialCap (times)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Family.Base W F A)
attribute [local instance] Temporal.Space.leaf_countable

def jetPatch (q : ℕ) :=
  eLpNorm ((W.scaledLeaf W.a W.scale).WLength q) 2 ((W.leafVolume W.a).restrict I.G.U)

def J (p : ℕ) : ℝ≥0∞ := I.jetPatch (p-1) + I.jetPatch p

def physicalLength (q : ℕ) (x : X) :=
  (W.scaledLeaf W.a W.scale).WLength q (I.G.pa x)

theorem physical_nonneg (q : ℕ) (x : X) : 0 ≤ I.physicalLength q x := Real.sqrt_nonneg _

theorem compact_cover_U : ∃ K : Set (W.Original W.a), IsCompact K ∧ I.G.U ⊆ K := by
  let f := (W.transport W.a W.b).symm ∘ I.y.symm
  have ht : closedBall (0:X) (4*F.R₂) ⊆ I.y.target :=
    (closedBall_subset_closedBall (F.preserved.trans (by norm_num)).le).trans I.cap.target
  have hf : ContinuousOn f (closedBall 0 (4*F.R₂)) :=
    (W.transport W.a W.b).symm.continuous.comp_continuousOn (I.y.continuousOn_symm.mono ht)
  refine ⟨_,(isCompact_closedBall _ _).image_of_continuousOn hf,?_⟩
  rw [I.U_eq]
  intro y hy
  exact ⟨_,ball_subset_closedBall hy.2,by
    unfold f; rw [Function.comp_apply,I.y.left_inv hy.1,Diffeomorph.symm_apply_apply]⟩

theorem jetPatch_finite (q : ℕ) : I.jetPatch q < ⊤ := by
  obtain ⟨K,hK,hs⟩ := I.compact_cover_U
  let f := (W.scaledLeaf W.a W.scale).WLength q
  have hf : Continuous f := (W.scaledLeaf W.a W.scale).continuous_WLength q
  have hv : W.leafVolume W.a K < ⊤ :=
    ((W.scaledLeaf W.a W.scale).spatial.toSmoothMetric.volumeMeasure_properties
      (EuclideanSpace.basisFun (Fin 3) ℝ)).2.1 _ hK
  letI : IsFiniteMeasure ((W.leafVolume W.a).restrict K) := isFiniteMeasure_restrict.mpr hv.ne
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hm := MemLp.of_bound (μ := (W.leafVolume W.a).restrict K) (p := 2)
    hf.aestronglyMeasurable C ((ae_restrict_mem hK.measurableSet).mono hC)
  exact (hm.mono_measure (Measure.restrict_mono_set _ hs)).2

theorem J_finite (p : ℕ) : I.J p < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨I.jetPatch_finite _,I.jetPatch_finite _⟩

theorem graph_restrict :
    I.cut.graphVolume = I.G.inducedA.restrict (ball (0:X) F.RU) := by
  rw [FamilyGeometry.inducedA,Family.Caps.induced,restrict_withDensity measurableSet_ball,
    Measure.restrict_restrict_of_subset (ball_subset_ball F.outer.le)]
  rfl

theorem trace_ae : ∀ᵐ x ∂I.cut.graphVolume, x ∈ I.cut.B :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := volume) measurableSet_ball)

theorem physical_bound (q : ℕ) :
    eLpNorm (I.physicalLength q) 2 I.cut.graphVolume ≤ I.jetPatch q := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [jetPatch,← Family.integral_sq,← Family.integral_sq]
  have he : (∫⁻ x, ‖I.physicalLength q x‖ₑ ^ 2 ∂I.cut.graphVolume) =
      ∫⁻ x in ball (0:X) F.RU, I.G.graphSq q x ∂I.G.inducedA := by
    rw [← I.graph_restrict]
    exact lintegral_congr_ae (I.trace_ae.mono fun _ hx => (I.G.graph_sq q hx).symm)
  rw [he,I.G.integral_a measurableSet_ball Subset.rfl]
  exact lintegral_mono_set I.G.graphs.2.2.1

theorem physical_continuous (q : ℕ) : ContinuousOn (I.physicalLength q) I.cut.B :=
  (W.scaledLeaf W.a W.scale).continuous_WLength q
    |>.comp_continuousOn I.G.chartA_smooth.1.continuousOn

end Family.Base
end Curvature.Registration
