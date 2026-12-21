import Curvature.WaveAtlas.Product.Charts
import Curvature.Geometry.MetricTransport.Wave

/-!
# Normal product and its representation in the original patches

The representation in Definition 132.27 is meaningful for any
Lorentzian field with these pullbacks. Lemma 132.24 constructs
one in the form of a normal foliation with the given initial forms.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Einstein (point spacetime spacePart)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

def clock {a : ℝ} {Y : Type*} (p : OpenSlab a Y) := p.1.val

namespace PatchFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {r R a Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (Q : PatchFamily P C T J)

structure Representation (a : ℝ) (ha : 0 < a) (α : A)
    (G : BilinearField A₄ (OpenSlab a Y)) : Prop where
  lorentz : IsLorentzian A₄ G
  pull : ∀ i p, p.2 ∈ L.U i → ∀ u v, G p u v =
    Einstein.metric (Q.G α i) (Q.chart a ha α i p)
      (mvfderiv A₄ (Q.chart a ha α i) p u) (mvfderiv A₄ (Q.chart a ha α i) p v)

structure Product (a : ℝ) (ha : 0 < a) (α : A) where
  d : NormalFoliation.Data (E := X) (interval a) Y
  representation : Q.Representation a ha α d.metric
  vacuum : d.smooth.Vacuum
  harmonic : ∀ p, d.smooth.wave clock p = 0
  past : ∀ p, Curvature.gradient A₄ d.metric clock p =
    -((d.lapseValue p)^2)⁻¹ • NormalFoliation.Data.timeField X p
  unit : ∀ x, d.n (0,x) = 1
  first : d.h 0 = P.g α
  second : d.second 0 = P.k α

end PatchFamily
end Curvature.WaveAtlas
