import Curvature.Registration.ReferenceSlab.Basic
import Curvature.Registration.ReferenceSlab.Derivative
import Curvature.DivCurl.Assembly.Norms
import Curvature.Cartan.MixedNorms

/-!
# Norms on every reference fibre

The time extrema in (R1) and (R2) include both caps. Mixed time
norms use restricted Lebesgue measure. Array norms use every entry
of each matrix, with multiplicity.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitSlab

open Harmonic (X)
open Connection (Mat)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {terminal : Bool} (R : UnitSlab terminal)

def kSize (s : R.J) (q : ℝ≥0∞) := eLpNorm (R.slab.level s).kLength q (R.μ s)

def kH1 (s : R.J) : ℝ≥0∞ :=
  let γ := (R.slab.level s).spatial
  let d := Tensor.covariantDerivative Initial.basis γ.toSmoothMetric (Tensor.ofFormField (R.k s))
  (R.kSize s 2 ^ 2 + R.slab.spatialSize s d 2 ^ 2) ^ (1 / 2 : ℝ)

def dkSize (s : R.J) : ℝ≥0∞ :=
  eLpNorm (fun p : R.Slice s => dkLength A R.C.metric R.τ R.C.atlas R.C.timelike p.val) 2 (R.μ s)

def curvatureSize (s : R.J) := eLpNorm (R.slab.curvatureLength ∘ R.j s) 2 (R.μ s)

def lapseError : ℝ≥0∞ := ⨆ p, ‖R.n p - 1‖ₑ

def lapseGradient : ℝ≥0∞ :=
  ⨆ s : R.J, ⨆ p : R.Slice s,
    ENNReal.ofReal ((R.slab.level s).spatial.tensorNorm
      ((Tensor.oneFormEquiv _).symm (mvfderiv S (R.n ∘ R.j s) p).toLinearMap))

def lapseHessian (s : R.J) : ℝ≥0∞ :=
  R.slab.spatialSize s
    (Tensor.hessian Initial.basis (R.slab.level s).spatial.toSmoothMetric (R.n ∘ R.j s)) 2

def logSize (s : R.J) (q : ℝ≥0∞) := eLpNorm (R.slab.level s).logLength q (R.μ s)

def ricciSize (s : R.J) := eLpNorm (R.slab.maximal_vacuum s).ricciLength 2 (R.μ s)

def low (s : R.J) : ℝ≥0∞ :=
  R.lapseHessian s + R.kH1 s + R.dkSize s + R.curvatureSize s

def arrayLength {ι : Type*} [Fintype ι] (F : ι → R.M → Mat) (p : R.M) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ∑ k, F i p j k ^ 2)

def arraySize {ι : Type*} [Fintype ι] (F : ι → R.M → Mat) (s : R.J) (q : ℝ≥0∞) :=
  eLpNorm (R.arrayLength F ∘ R.j s) q (R.μ s)

local instance leafCountable (s : R.J) :
    SecondCountableTopology (R.Slice s) := Topology.IsEmbedding.subtypeVal.secondCountableTopology

def arrayMixed {ι : Type*} [Fintype ι] (F : ι → R.M → Mat)
    (q : ℝ≥0∞) (r : Cartan.Mixed.Size) :=
  eLpNorm (fun s => r.eval (R.cartan.slab.slice (EuclideanSpace.basisFun (Fin 3) ℝ) s)
    (fun p => (R.arrayLength F p).toNNReal)) q (volume.restrict R.J.carrier)

def remainder := R.arrayMixed (R.potential.error R.C) 2 (.lp ⊤)

end Curvature.Registration.UnitSlab
