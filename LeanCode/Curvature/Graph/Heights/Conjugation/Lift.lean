import Curvature.Graph.Heights.Conjugation.Domain

/-!
# Smooth pointwise action on L⁴ fields

Factor the dependence on the unknown through a first-jet field
and an L⁴ input. The continuous coefficient acts via the bounded
bilinear Hölder pairing.
-/

open Filter MeasureTheory Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Conjugation
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

set_option backward.isDefEq.respectTransparency false

private theorem finite_clm (G H : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ G] [FiniteDimensional ℝ H] :
    FiniteDimensional ℝ (G →L[ℝ] H) := inferInstance

scoped instance : FiniteDimensional ℝ (Hess →L[ℝ] ℝ) := finite_clm Hess ℝ
scoped instance : FiniteDimensional ℝ (Hess →L[ℝ] Hess) := finite_clm Hess Hess

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {L : Layout Y p.r p.R p.N} {S : Selection p L}
    {i : Index S} (P : Ball S i)

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ H] {D : Set E}

private theorem apply_smooth {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : U →L[ℝ] V →L[ℝ] W) {f : E → U} {g : E → V}
    (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (fun z => T (f z) (g z)) D :=
  (T.contDiff.comp_contDiffOn hf).clm_apply hg

theorem multiply_smooth {f : E → X →ᵇ (G →L[ℝ] H)} {g : E → Lp G 4 P.μ}
    (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (fun z => applyLp P (f z) (g z)) D :=
  apply_smooth (U := X →ᵇ (G →L[ℝ] H)) (V := Lp G 4 P.μ) (W := Lp H 4 P.μ)
    (applyLp P (V := G) (W := H)) hf hg

theorem inject_smooth {f : E → X →ᵇ G} (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (fun z => inject P 4 (f z)) D :=
  (inject P (V := G) 4).contDiff.comp_contDiffOn hf

omit [FiniteDimensional ℝ G] in
theorem last_smooth (T : E →L[ℝ] Lp G 4 P.μ) :
    ContDiff ℝ ∞ (fun z : Params E => T z.2) :=
  T.contDiff.comp contDiff_snd

end Curvature.Graph.Heights.Conjugation
