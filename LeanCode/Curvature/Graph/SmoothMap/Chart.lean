import Curvature.Graph.SmoothMap.Rectangle
import Curvature.Graph.SmoothMap.Patch
import Curvature.Graph.SmoothMap.Assembly

/-!
# Assembly by the bounded linear label selection

The smooth map is defined on the whole parameter space and tested
on the prescribed open rectangle. Its coordinate identity requires
agreement of the representatives on overlaps. At the initial point
a separate lifting statement identifies the derivative by any given
global representative.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap

open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (read working extended patch larger label)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

@[reducible] scoped instance parameterGroup : NormedAddCommGroup (Parameter D δ) := inferInstance
@[reducible] scoped instance parameterSpace : NormedSpace ℝ (Parameter D δ) := inferInstance
structure Charts (δ T l : ℝ) (K : ℕ → ℝ) where
  time : 0 < T
  slope : 0 < l
  A : Labels.Index S → X → Jet → Hess →L[ℝ] ℝ
  B : Labels.Index S → X → Jet → ℝ
  estimates (i) : Coefficients (patch S i) (1/2-δ) (jetDomain T l) K (A i) (B i)

variable {T l : ℝ} {K : ℕ → ℝ}
    (c : Charts S δ T l K)

def localField (i : Labels.Index S) : Parameter D δ → (patch S i).Arrays (1/2-δ) ℝ :=
  (c.estimates i).patchMap (admissible S D he hr hd d hc c.time c.slope i)

def whole : Parameter D δ → d.atlas.Y δ :=
  assemble (Labels.transferCLM S (Labels.enumeration S) D he hr d hc δ)
    (localField S D he hr hd d hc c)

def radiusBound (Λ T l : ℝ) := T/4 + chartRadius S D hd Λ T l

def first (Λ T l : ℝ) (K : ℕ → ℝ) :=
  firstCost (1+Labels.constant S D hd Λ) (radiusBound S D hd Λ T l) K

def secondCostOn (Λ T l : ℝ) (K : ℕ → ℝ) :=
  secondCost (1+Labels.constant S D hd Λ) (radiusBound S D hd Λ T l) K

def countCost (Λ : ℝ) := Labels.constant S D hd Λ * Fintype.card (Labels.Index S)

theorem localField_smooth (i : Labels.Index S) :
    ContDiffOn ℝ ∞ (localField S D he hr hd d hc c i) (rectangle S D hd Λ T l) :=
  (c.estimates i).patchMap_smooth _

theorem whole_smooth :
    ContDiffOn ℝ ∞ (whole S D he hr hd d hc c) (rectangle S D hd Λ T l) :=
  assemble_smooth _ _ (localField_smooth S D he hr hd d hc c)

theorem whole_zero : whole S D he hr hd d hc c 0 = 0 :=
  assemble_zero _ _ fun i => (c.estimates i).patchMap_zero _

end Curvature.Graph.SmoothMap
