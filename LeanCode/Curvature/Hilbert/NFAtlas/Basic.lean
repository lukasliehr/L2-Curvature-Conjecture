import Curvature.ClassicalLapse.Notation
import Curvature.Hilbert.Commuted.Jets

/-!
# Common real bounds in the original normal charts

Lemma 6.36 uses only a finite list of nonnegative inputs at each
order. We first impose one upper bound on this list. The chart index
is kept separate from every tensor index and from the time parameter.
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

namespace Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)

structure Limited (q : ℕ) (W : ℝ) : Prop where
  one : 1 ≤ W
  constant : F.c ≤ W
  sobolev : F.S₀ ≤ W
  time : d ≤ W
  kinetic : F.K ≤ W
  order : F.Q (q+3) ≤ W
  initial : (hSize (q+2) (A.first (F.g 0))).toReal ≤ W

theorem Limited.mono {q : ℕ} {W W' : ℝ} {F : Family A 0 d 0}
    (h : F.Limited q W) (hW : W ≤ W') : F.Limited q W' :=
  ⟨h.one.trans hW,h.constant.trans hW,h.sobolev.trans hW,h.time.trans hW,
    h.kinetic.trans hW,h.order.trans hW,h.initial.trans hW⟩

def kt (t : ℝ) (ht : t ∈ Icc 0 d) (j : ℕ) :=
  (F.metric t ht).covJets (F.k_regular t ht).coarea j

def nt (t : ℝ) (ht : t ∈ Icc 0 d) (j : ℕ) :=
  Hilbert.Commuted.jet (F.metric t ht) (F.n t) j

def size (q : ℕ) (t : ℝ) : ℝ≥0∞ :=
  hSize q (A.first (F.g t)) + hSize q (A.form (F.k t)) + hSize q (A.df (F.n t))

end Family

namespace NFAtlas

def Bounded {E : Type*} [NormedAddCommGroup E] (D : Region) (B : ℝ) (u : X → E) : Prop :=
  (∀ x ∈ D, ‖u x‖ ≤ B) ∧ eLpNorm u 2 (vol D) ≤ ENNReal.ofReal B

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)

/-- The two types of chart arrays used in the induction. -/
def Inputs (q : ℕ) (B : ℝ) : Prop :=
  ∀ t, ∀ ht : t ∈ Icc 0 d, ∀ i,
    (∀ j ≤ q+1, Bounded (Ω i) B (A.components (F.kt t ht j) i)) ∧
    ∀ j, 1 ≤ j → j ≤ q+1 → Bounded (Ω i) B (A.components (F.nt t ht j) i)

end NFAtlas
end Curvature.ClassicalLapse
