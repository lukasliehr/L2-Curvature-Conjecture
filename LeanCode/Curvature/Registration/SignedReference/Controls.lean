import Curvature.Registration.ReferenceSlab.Norms
import Curvature.Registration.ReferenceSlab.Phase

/-!
# Signed reference controls

Items (2), (3), (4) and (5) of `st:fm188-1:signed-reference`.
Each spatial derivative is taken entry by entry in the supplied
frame. Only the displayed mixed norms take an essential supremum
in time. In particular every estimate in the sum of slice norms
continues to constrain both end faces.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitSlab

open Harmonic (X)
open Connection (Mat matrix D)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {terminal : Bool} (R : UnitSlab terminal)

def d {ι : Type*} (F : ι → R.M → Mat) (k : Spatial × ι) :=
  matrix (D A (R.C.e k.1.succ)) (F k.2)

def dt {ι : Type*} (F : ι → R.M → Mat) (i : ι) := matrix R.C.T (F i)

def A₀ (_ : Unit) := R.C.temporalA

def E₀ := R.potential.error R.C

def error (a : Slot) : R.M → Mat := Fin.cases R.C.temporalA R.E₀ a

def Z (ab : Slot × Slot) (p : R.M) : Mat :=
  let a := ab.1
  let b := ab.2
  matrix (D A (R.C.e a)) (R.error b) p - matrix (D A (R.C.e b)) (R.error a) p -
    (∑ c, R.C.structureCoeff a b c p • R.C.A c p) + Connection.comm (R.C.A a p) (R.C.A b p)

def curlA (i : Spatial) (p : R.M) : Mat :=
  ∑ j, ∑ k, WeylArray.epsilon i j k • R.d R.C.spatialA (j,k) p

def potentialEquation : Prop :=
  ∀ s : R.J, ∀ x : R.Slice s, ∀ i j k,
    -R.C.restrictedLaplacian (R.cartan.level s) (fun p => R.potential.B i p j k) x =
      R.curlA i x.val j k

def inEnergy : Prop :=
  ∀ s : R.J, MemLp (R.arrayLength R.potential.B ∘ R.j s) 6 (R.μ s) ∧
    MemLp (R.arrayLength (R.d R.potential.B) ∘ R.j s) 2 (R.μ s)

def intersection {ι : Type*} [Fintype ι] (F : ι → R.M → Mat) (s : R.J) (q r : ℝ≥0∞) :=
  R.arraySize F s q + R.arraySize F s r

def sliceBudget (s : R.J) : ℝ≥0∞ :=
  R.intersection R.C.spatialA s 2 6 + R.intersection R.C.A s 4 6 +
  (R.logSize s 3 + R.logSize s 6) + (R.kSize s 3 + R.kSize s 6) +
  R.curvatureSize s + R.ricciSize s +
  R.arraySize (R.d R.C.spatialA) s 2 + R.arraySize (R.dt R.C.spatialA) s 2 +
  R.arraySize (R.d (R.d R.potential.B)) s 2 + R.arraySize (R.d (R.dt R.potential.B)) s 2 +
  R.intersection (R.d R.potential.B) s 2 6 + R.arraySize (R.dt R.potential.B) s 6 +
  R.arraySize (R.d R.A₀) s 2 + R.arraySize (R.d R.A₀) s 3

def sobolev (M : ℝ) : Prop :=
  ∀ s : R.J, ∀ w : R.Slice s → ℝ, ContMDiff S 𝓘(ℝ,ℝ) ∞ w → HasCompactSupport w →
    eLpNorm w 6 (R.μ s) ≤ ENNReal.ofReal M *
      eLpNorm (fun p => (R.slab.level s).spatial.tensorNorm
        ((Tensor.oneFormEquiv _).symm (mvfderiv S w p).toLinearMap)) 2 (R.μ s)

local instance controlCountable (s : R.J) :
    SecondCountableTopology (R.Slice s) := Topology.IsEmbedding.subtypeVal.secondCountableTopology

def errorDerivative : ℝ≥0∞ :=
  eLpNorm (fun s =>
    let μ := R.cartan.slab.slice (EuclideanSpace.basisFun (Fin 3) ℝ) s
    let f := R.arrayLength (R.d R.E₀)
    eLpNorm f 2 μ + eLpNorm f 3 μ) ⊤ (volume.restrict R.J.carrier)

def mixedBudget : ℝ≥0∞ :=
  R.arrayMixed R.A₀ 2 (.lp ⊤) + R.arrayMixed (R.dt R.A₀) 2 (.lp (42/13)) +
    R.arrayMixed R.Z ⊤ .weakThree

structure SignedBounds (ph : Fin 2 → UnitPhase R) (M η : ℝ) : Prop where
  lapse : ∀ p, 1/2 ≤ R.n p
  low : R.lapseError + R.lapseGradient + (⨆ s, R.low s) + (⨆ i, (ph i).flux) ≤
    ENNReal.ofReal (M * η)
  phase : ∀ i, (ph i).Bounds M η
  potential : R.potentialEquation
  energy : R.inEnergy
  remainder : R.remainder ≤ ENNReal.ofReal (M * η^2)
  slice : (⨆ s, R.sliceBudget s) ≤ ENNReal.ofReal (M * η)
  sobolev : R.sobolev M
  derivative : R.errorDerivative ≤ ENNReal.ofReal (M * η^2)
  mixed : R.mixedBudget ≤ ENNReal.ofReal (M * η)

end Curvature.Registration.UnitSlab
