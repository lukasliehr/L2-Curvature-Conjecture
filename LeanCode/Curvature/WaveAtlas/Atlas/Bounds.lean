import Curvature.WaveAtlas.Atlas.Layout
import Curvature.Weighted.ExteriorMetric
import Curvature.Weighted.TensorChange.Ellipticity
import Curvature.Sobolev.ThreeSmooth

/-!
# Full-domain bounds in the given charts

Definition `st:wave-atlas:atlas`. The two bounds share the core
test. Their exterior tests are different. The unweighted derivative
test uses the actual first spatial derivatives, with a square sum
over every component and every multi-index. Smooth data on the
given manifold supply the local Sobolev hypotheses independently
of these size bounds.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X metricMatrix)
open Weighted (weightedNorm unweightedNorm exterior)
open Weighted.TensorChange (Comparable)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R : ℝ} {N : ℕ}

def array (χ : OpenPartialHomeomorph Y X) (k : BilinearField S Y)
    (x : X) : EndChart.Array :=
  WithLp.toLp 2 fun ij => metricMatrix χ k x ij.1 ij.2

def deviation (χ : OpenPartialHomeomorph Y X) (g : BilinearField S Y) :=
  Weighted.ExteriorMetric.deviation (metricMatrix χ g)

def derivative (χ : OpenPartialHomeomorph Y X) (g : BilinearField S Y) :=
  Sobolev.classicalGradient (array χ g)

theorem array_apply (χ : OpenPartialHomeomorph Y X) (k : BilinearField S Y)
    (x : X) (i : Fin 3 × Fin 3) : array χ k x i =
    Atlas.coefficients χ k x (Initial.basis i.1) (Initial.basis i.2) := by
  simp only [array,metricMatrix,Matrix.of_apply,Initial.basis,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply,Sobolev.axis,WithLp.ofLp_toLp]

theorem array_eq (e : EndChart Y) (k : BilinearField S Y) : array e.chart k = e.array k :=
  funext fun x => PiLp.ext (array_apply _ _ x)

theorem deviation_eq (e : EndChart Y) (g : BilinearField S Y) :
    deviation e.chart g = e.metricArray g :=
  funext fun x => PiLp.ext fun i => congrArg (· - if i.1 = i.2 then 1 else 0)
    (array_apply e.chart g x i)

theorem array_smooth {χ : OpenPartialHomeomorph Y X} (hχ : χ ∈ maximalAtlas S ∞ Y)
    {k : BilinearField S Y} (hk : Atlas.SmoothEntries Initial.basis k) :
    ContDiffOn ℝ ∞ (array χ k) χ.target :=
  (contDiffOn_piLp 2).mpr fun i => (hk χ hχ i.1 i.2).congr fun x _ => array_apply _ _ x i

theorem deviation_smooth {χ : OpenPartialHomeomorph Y X} (hχ : χ ∈ maximalAtlas S ∞ Y)
    {g : BilinearField S Y} (hg : Atlas.SmoothEntries Initial.basis g) :
    ContDiffOn ℝ ∞ (deviation χ g) χ.target := by
  refine (contDiffOn_piLp 2).mpr fun i => ?_
  exact ((contDiffOn_piLp 2).mp (array_smooth hχ hg) i).sub
    (contDiffOn_const (c := if i.1 = i.2 then (1:ℝ) else 0))

theorem derivative_smooth {χ : OpenPartialHomeomorph Y X} (hχ : χ ∈ maximalAtlas S ∞ Y)
    {g : BilinearField S Y} (hg : Atlas.SmoothEntries Initial.basis g) :
    ContDiffOn ℝ ∞ (derivative χ g) χ.target :=
  (contDiffOn_piLp 2).mpr fun _ =>
    ((array_smooth hχ hg).fderiv_of_isOpen χ.open_target (by simp)).clm_apply contDiffOn_const

namespace Layout

variable (L : Layout Y r R N) (g k : BilinearField S Y)

structure Controlled (Λ : ℝ) : Prop where
  lower : 1 ≤ Λ
  comparison : ∀ i, ∀ x ∈ (L.chart i).target, Comparable (metricMatrix (L.chart i) g x) Λ⁻¹ Λ

def coreSize (i : Fin N) :=
  unweightedNorm (Weighted.ball (2*r)) 3 (deviation (L.φ i) g) +
    unweightedNorm (Weighted.ball (2*r)) 2 (array (L.φ i) k)

def mixedSize :=
  weightedNorm (exterior R) 2 (-1/2) (deviation L.Φ g) +
    weightedNorm (exterior R) 1 (-3/2) (array L.Φ k) +
    unweightedNorm (exterior R) 2 (derivative L.Φ g) +
    unweightedNorm (exterior R) 2 (array L.Φ k)

def weightedSize :=
  weightedNorm (exterior R) 3 (-1/2) (deviation L.Φ g) +
    weightedNorm (exterior R) 2 (-3/2) (array L.Φ k)

structure MixedBound (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  core : ∀ i, L.coreSize g k i ≤ ENNReal.ofReal M
  exterior : L.mixedSize g k ≤ ENNReal.ofReal M

structure WeightedBound (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  core : ∀ i, L.coreSize g k i ≤ ENNReal.ofReal M
  exterior : L.weightedSize g k ≤ ENNReal.ofReal M

end Layout
end Curvature.WaveAtlas
