import Curvature.ClassicalLapse.Family.Atlas
import Curvature.Extension.Classical.Notation
import Curvature.Sobolev.ThreeSmooth

/-!
# Norms in the original normal charts

The norm in Definition 136.1 sums over the chart and multi-index,
taking one Euclidean array norm inside the integral. The ambient
sets of the test functions are the smaller chart targets.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

section Norms

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

def lpSize (p : ℝ≥0∞) (u : Fin (N+1) → X → E) : ℝ≥0∞ :=
  ∑ i, eLpNorm (u i) p (vol (Ω i))

variable [NormedSpace ℝ E]

def hSize (q : ℕ) (u : Fin (N+1) → X → E) : ℝ≥0∞ :=
  ∑ i, Wnorm (Ω i) q 2 (u i)

def InH (q : ℕ) (u : Fin (N+1) → X → E) : Prop :=
  ∀ i, MemW (Ω i) q 2 (u i)

theorem hSize_eq (q : ℕ) (u : Fin (N+1) → X → E) :
    hSize q u = ∑ i, ∑ β : JetIndex q,
      eLpNorm (Weighted.derivative (Ω i) β.val (u i)) 2 (vol (Ω i)) := rfl

theorem inH_iff (q : ℕ) (u : Fin (N+1) → X → E) :
    InH q u ↔ (∀ i, ∀ β : JetIndex q, Sobolev.HasWeakPartial (Ω i) β.val
      (u i) (Weighted.derivative (Ω i) β.val (u i))) ∧ hSize q u < ⊤ := by
  simp only [InH,MemW,hSize,ENNReal.sum_lt_top,Finset.mem_univ,forall_true_left]
  exact ⟨fun h => ⟨fun i => (h i).2.1,fun i => (h i).2.2⟩,
    fun h i => ⟨by norm_num,h.1 i,h.2 i⟩⟩

theorem InH.finite {q : ℕ} {u : Fin (N+1) → X → E} (h : InH q u) :
    hSize q u < ⊤ := ((inH_iff _ _).mp h).2

end Norms

namespace Atlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ} (A : Atlas M N)

def components {r s : ℕ} (T : Tensor.Field X M r s) (i : Fin (N+1)) :=
  Hilbert.chartComponents (A.chart i) T

def form (k : BilinearField I M) (i : Fin (N+1)) (y : X) : MatArray :=
  Extension.Classical.entries.symm (metricMatrix (A.chart i) k y)

def first (k : BilinearField I M) (i : Fin (N+1)) :=
  classicalGradient (A.form k i)

def scalar (f : M → ℝ) (i : Fin (N+1)) := f ∘ (A.chart i).symm

def df (f : M → ℝ) (i : Fin (N+1)) :=
  classicalGradient (A.scalar f i)

/-- The three coordinate slots remain distinct from the chart index. -/
def connection (g : BilinearField I M) (i : Fin (N+1)) (y : X) :
    EuclideanSpace ℝ (Fin 3 × Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun abc => Tensor.gamma Initial.basis g (A.chart i) y
    (Sobolev.axis abc.2.1) abc.1 abc.2.2

end Atlas

end Curvature.ClassicalLapse
