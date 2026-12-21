import Curvature.Atoms.WeakRegular.Along.Components

/-!
# The ambient derivative in a fixed chart

For `st:strategyoftheproof:weakly-regular`, the inhomogeneous term in
the Christoffel transformation is exactly the second derivative in the
change of vector components. The formula uses only the values of the
field on the face.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary
open Chart

local notation "A" => 𝓡∂ 3
variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {j : M → N}
    [IsManifold J ∞ N] {r : N} {p : M} {G : F → Form F} {U : Set F}

local notation "B" => 𝓘(ℝ,F)

theorem derivative_chart (hg : SmoothMetric J g) (hj : MDifferentiableAt A J j p)
    (hG : MetricRepresentative J g r (j p) G U)
    {Y : Along J j} (hY : MDifferentiableAt A B (fun z => chartD J r (j z) (Y z)) p)
    (v : TangentSpace A p) :
    chartD J r (j p) (Hypersurface.derivativeAlong A J hg j Y p v) =
      mvfderiv A (fun z => chartD J r (j z) (Y z)) p v +
        christoffel G (extChartAt J r (j p))
          (chartD J r (j p) (mfderiv A J j p v)) (chartD J r (j p) (Y p)) := by
  let q := j p
  let Z := fun z => chartD J q (j z) (Y z)
  let H := hg.representative q
  obtain ⟨_,hH⟩ := hg.representative_spec q
  have hd := Overlap.deriv_components hj hG.source hH.source hY v
  have hc := Overlap.connection hG hH (chartD J r q (mfderiv A J j p v))
    (chartD J r q (Y p))
  dsimp only at hc hd
  apply (Overlap.bijective hG.source hH.source).1
  rw [Overlap.differential hG.source hH.source,map_add,hc,
    Overlap.differential hG.source hH.source,Overlap.differential hG.source hH.source]
  change chartD J q q ((chartD J q q).inverse
    (mvfderiv A Z p v + christoffel H (extChartAt J q q)
      (chartD J q q (mfderiv A J j p v)) (Z p))) = _
  rw [(chartD_invertible J hH.source).self_apply_inverse]
  change mvfderiv A Z p v = _ at hd
  rw [hd,add_assoc]
  rfl

end Curvature.Atoms.NullFace
