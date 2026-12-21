import Curvature.Registration.Family.Cylinder.Basic
import Curvature.Measure.Coarea.FoliationChart.Volume

/-!
# Agreement of the full leaf measures

For Definition 125.5(ii) (`st:fm188-1:family`), use the global
normal label diffeomorphism itself as a metric chart. The restriction
to a smaller coordinate ball can then only decrease a norm.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf Model)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace Family

variable {K v₀ η M : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    (B : SignedWitness true M η) {ψ : StripCap W B.R}
    (G : FamilyGeometry W F B.R ψ) (hs : F.C' * η ∈ Ioc (0:ℝ) 1)

local instance countableLeaf (R : UnitSlab true) (s : R.J) :
    SecondCountableTopology (R.Slice s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem coordMeasure (s : B.R.J) :
    ((cylinder B G hs).μ s.val).map (B.R.label s) = B.R.μ s := by
  let e := B.R.label s
  let χ := e.symm.toHomeomorph.toOpenPartialHomeomorph
  have hc : χ ∈ maximalAtlas S ∞ (B.R.Slice s) :=
    (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨e.symm.contMDiff.contMDiffOn,e.contMDiff.contMDiffOn⟩
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hd (x : X) : (cylinder B G hs).ρ (s.val,x) =
      (MetricCoordinates.fromAtlas hc).density b (B.R.γ s) x := by
    erw [Coarea.density_formula b (B.R.slab.level s).spatial hc (mem_univ _),
      Harmonic.gram_metricMatrix]
    apply congrArg Real.sqrt
    apply congrArg Matrix.det
    ext i j
    change B.R.coordMetric (s.val,x) (0,Sobolev.axis i) (0,Sobolev.axis j) =
      B.R.γ s (e x) (mfderiv S S e x (Sobolev.axis i)) (mfderiv S S e x (Sobolev.axis j))
    rw [B.R.coordMetric_apply,B.R.frame_spatial,B.R.frame_spatial]
    rfl
  have he : (cylinder B G hs).μ s.val = Coarea.weightedVolume b hc (B.R.γ s) := by
    unfold Coarea.weightedVolume
    rw [show χ.target = univ from rfl,Measure.restrict_univ]
    exact withDensity_congr_ae (.of_forall fun x => congrArg ENNReal.ofReal (hd x))
  rw [he]
  have H := Coarea.map_chart_symm b (B.R.slab.level s).spatial hc
  rw [show χ.source = univ from rfl,Measure.restrict_univ] at H
  exact H

end Family
end Curvature.Registration
