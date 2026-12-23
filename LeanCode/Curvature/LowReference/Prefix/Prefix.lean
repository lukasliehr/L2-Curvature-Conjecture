import Curvature.LowReference.Prefix.WaveRecord
import Curvature.NormalRecord.Potential
import Curvature.Optical.Lapse.Potential.Arrays
import Curvature.ProductSlab.Sources.Mixed

/-!
# A prepared improvement prefix

Definition `st:fd180-2:prefix`. The low parameters contain the choices of the normal record with the
frequency profile and the preparation, the constants of the optical and wave fields with the cap
threshold and the graph weight, and the number `C₀ ≥ max{16,C_prep}`. They are fixed before `M ≥ 1`,
`d_* > 0`, `ε ∈ (0,1]`, the length S and the datum. A prefix consists of a normal record, its wave
record and the bound of the initial curvature, all on one product `[0,S] × ℝ³`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.NormalRecord

open Angular (Space Sphere)
open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open Optical.Lapse (curlArray)
open Optical.NormalData (Sign)
open Strategy (Pair)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The low parameters of a prepared prefix. -/
structure PrefixChoices (p : Parameters A) where
  low : Low p
  wave : WaveChoices low
  C₀ : ℝ
  lower : max 16 low.Cprep ≤ C₀

/-- The multipliers `C₀`, M and `d_*`, where the first one belongs to the low parameters. -/
def PrefixChoices.multipliers (Q : PrefixChoices p) {M d : ℝ} (hM : 1 ≤ M) (hd : d ∈ Ioc (0:ℝ) 1) :
    Multipliers Q.low := ⟨Q.C₀,M,d,Q.lower,hM,hd⟩

/-- **Definition** `st:fd180-2:prefix`. -/
structure Prefix (Q : PrefixChoices p) (M d ε : ℝ) where
  one_le : 1 ≤ M
  range : d ∈ Ioc (0:ℝ) 1
  record : Record.{u} (Q.multipliers one_le range) ε
  optical : WaveRecord Q.wave record
  initial : record.datum.framed.leafSize 0 2 record.datum.framed.R ≤ ENNReal.ofReal ε

namespace Record

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The independent lowered entries of the potential B in the original labels. -/
def potentials (a : Fin 3 × Pair) (z : ChartPoint) : ℝ := N.B a (N.product z)

/-- The remainder `E₀ = A - curl B` with `(curl B)_i = ∑ ε_{ijl} e_j B_l`. -/
def remainder (a : Fin 3 × Pair) (z : ChartPoint) : ℝ :=
  N.datum.framed.pairs a z - curlArray (N.datum.framed.d N.potentials) a z

/-- The number `e_rem = ‖E₀‖_{L²_t L^∞}`. -/
def remainderNorm : ℝ≥0∞ := N.datum.framed.mixed 2 ⊤ N.remainder

/-- The face `H_{r,s}(σ,ω,v) = {r ≤ t ≤ s, u_σ(t,x,ω) = v}`. -/
def cutFace (r s : ℝ) (σ : Sign) (θ : Sphere) (v : ℝ) : Set (N.datum.framed.times × Space) :=
  {q | q.1.val ∈ Icc r s ∧ N.phases.joint σ (q,θ) = v}

/-- The measure `dν_H = n dt dA_t` of the face `H_{r,s}(σ,ω,v)`. -/
def cutMeasure (r s : ℝ) (σ : Sign) (θ : Sphere) (v : ℝ) :
    Measure (N.datum.framed.times × Space) :=
  (N.phases.face σ θ v).restrict {q | q.1.val ∈ Icc r s}

end Record

end Curvature.NormalRecord
