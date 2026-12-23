import Curvature.Connection.Temporal.Arrays
import Curvature.Connection.Temporal.ChartOperator
import Curvature.Connection.Temporal.ProductEntries

/-!
# Statement of the time-continuous norms of the temporal connection

For `st:connection:temporal-norms:continuity`. The arrays of the proposition are fields on the slab
of a normal product. The list of the hypotheses and the list of the conclusions are read twice, for
continuity of the paths and for a bound of their suprema. In the statement of the bound the constant
is chosen before the setting.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Coulomb.Window (LpPath pathNorm densityMeasure)
open Optical.NormalData (Event)
open Sobolev (axis classicalGradient)
open Weighted (unweightedNorm)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

section Arrays

variable {C : Setting I g t} {a b : ℝ} (N : NormalProduct C a b) {ι : Type}

/-- The metric `g_{αβ}`. -/
def metricArray (z : Event) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun k => N.chart.gram z k.1 k.2

/-- The identity matrix. -/
def identityArray : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun k => if k.1 = k.2 then 1 else 0

/-- The inverse metric `g^{αβ}`. -/
def inverseArray (z : Event) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun k => N.chart.inv z k.1 k.2

/-- The lapse and its inverse. -/
def lapseArray (z : Event) : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ => N.chart.n z
def inverseLapse (z : Event) : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ => (N.chart.n z)⁻¹

/-- The frame `E_i^α`. -/
def frameArray (z : Event) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun k => N.chart.frame k.1 z k.2

/-- All lowered entries of `A = (A₁,A₂,A₃)` and of `A₀`. -/
def spaceArray (z : Event) : EuclideanSpace ℝ (Fin 3 × Fin 4 × Fin 4) :=
  WithLp.toLp 2 fun k => N.chart.entry k.1.succ k.2.1 k.2.2 z
def timeEntries (z : Event) : EuclideanSpace ℝ (Fin 4 × Fin 4) :=
  WithLp.toLp 2 fun k => N.chart.entry 0 k.1 k.2 z

/-- The acceleration `a_i = e_i (log n)`. -/
def accelArray (z : Event) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    fderivWithin ℝ (fun y => Real.log (N.chart.n y)) N.Ω z ((0:ℝ),N.chart.frame i z)

/-- The frame derivatives `(e_i F)_i` and the normal derivative `T F = n⁻¹ ∂ₜ F`. -/
def frameD (F : Event → EuclideanSpace ℝ ι) (z : Event) : EuclideanSpace ℝ (Fin 3 × ι) :=
  WithLp.toLp 2 fun k => fderivWithin ℝ (fun y => F y k.2) N.Ω z ((0:ℝ),N.chart.frame k.1 z)
def normalD [Fintype ι] (F : Event → EuclideanSpace ℝ ι) (z : Event) : EuclideanSpace ℝ ι :=
  (N.chart.n z)⁻¹ • dot N.Ω F z

/-- The slices of a field and of its spatial coordinate derivative. -/
def slices {Y : Type*} (F : Event → Y) (r : ℝ) (x : X) : Y := F (r,x)
def gradients [Fintype ι] (F : Event → EuclideanSpace ℝ ι) (r : ℝ) :
    X → Sobolev.Gradient 3 (EuclideanSpace ℝ ι) := classicalGradient fun x => F (r,x)

/-- The input paths of (1), (2) and (3). `L p V` is read for `C(I;L^p)` and `S V` for `C(I;H²)`. -/
structure Inputs
    (L : ∀ {κ : Type} [Fintype κ], ℝ≥0∞ → (ℝ → X → EuclideanSpace ℝ κ) → Prop)
    (S : ∀ {κ : Type} [Fintype κ], (ℝ → X → EuclideanSpace ℝ κ) → Prop)
    (S' : ∀ {κ : Type} [Fintype κ], (ℝ → X → Sobolev.Gradient 3 (EuclideanSpace ℝ κ)) → Prop) :
    Prop where
  metric : L ⊤ (slices (metricArray N)) ∧ L ⊤ (slices (dot N.Ω (metricArray N)))
  inverse : L ⊤ (slices (inverseArray N)) ∧ L ⊤ (slices (dot N.Ω (inverseArray N)))
  lapse : L ⊤ (slices (lapseArray N)) ∧ L ⊤ (slices (dot N.Ω (lapseArray N)))
  inverse_lapse : L ⊤ (slices (inverseLapse N)) ∧ L ⊤ (slices (dot N.Ω (inverseLapse N)))
  frame : L ⊤ (slices (frameArray N)) ∧ L ⊤ (slices (dot N.Ω (frameArray N)))
  metric_gradient : S' (gradients (metricArray N))
  frame_gradient : S' (gradients (frameArray N))
  space : S (slices (spaceArray N)) ∧ S (slices (dot N.Ω (spaceArray N)))
  accel : S (slices (accelArray N)) ∧ S (slices (dot N.Ω (accelArray N)))
  space_second : L 2 (slices (dot N.Ω (dot N.Ω (spaceArray N))))
  time : L 6 (slices (timeEntries N)) ∧ L 6 (slices (dot N.Ω (timeEntries N)))
  time_gradient : S' (gradients (timeEntries N)) ∧ S' (gradients (dot N.Ω (timeEntries N)))

/-- The seven output paths. -/
structure Outputs
    (L : ∀ {κ : Type} [Fintype κ], ℝ≥0∞ → (ℝ → X → EuclideanSpace ℝ κ) → Prop) : Prop where
  four : L 4 (slices (timeEntries N))
  top : L ⊤ (slices (timeEntries N))
  first_two : L 2 (slices (frameD N (timeEntries N)))
  first_three : L 3 (slices (frameD N (timeEntries N)))
  second : L (3/2) (slices (frameD N (frameD N (timeEntries N))))
  normal : L (42/13) (slices (normalD N (timeEntries N)))
  normal_gradient : L (14/9) (slices (frameD N (normalD N (timeEntries N))))

/-- The sum of the seven output suprema. -/
def outputSum (μ : Measure X) : ℝ≥0∞ :=
  pathNorm (Icc a b) 4 μ (slices (timeEntries N)) +
  pathNorm (Icc a b) ⊤ μ (slices (timeEntries N)) +
  pathNorm (Icc a b) 2 μ (slices (frameD N (timeEntries N))) +
  pathNorm (Icc a b) 3 μ (slices (frameD N (timeEntries N))) +
  pathNorm (Icc a b) (3/2) μ (slices (frameD N (frameD N (timeEntries N)))) +
  pathNorm (Icc a b) (42/13) μ (slices (normalD N (timeEntries N))) +
  pathNorm (Icc a b) (14/9) μ (slices (frameD N (normalD N (timeEntries N))))

/-- The pointwise hypotheses of (1). -/
structure Pointwise (Λ c : ℝ) : Prop where
  ratio : 1 ≤ Λ
  pos : 0 < c
  le_one : c ≤ 1
  elliptic : ∀ r ∈ Icc a b, ∀ x v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ N.chart.h (r,x) v v ∧
    N.chart.h (r,x) v v ≤ Λ * ‖v‖ ^ 2
  lapse : ∀ r ∈ Icc a b, ∀ x : X, N.chart.n (r,x) ∈ Icc c 1
  tail : ∀ r ∈ Icc a b, Tendsto (fun R : ℝ => eLpNorm
    (fun x : X => metricArray N (r,x) - identityArray) ⊤ (volume.restrict {x | R < ‖x‖}))
      atTop (𝓝 0)

/-- The input paths are continuous. -/
def InputPaths : Prop := Inputs N (fun p V => LpPath (Icc a b) p volume V)
  (fun V => HPath (Icc a b) 2 V) fun V => HPath (Icc a b) 2 V

/-- The input suprema are at most B. -/
def InputBounds (B : ℝ) : Prop :=
  Inputs N (fun p V => ∀ r ∈ Icc a b, eLpNorm (V r) p volume ≤ ENNReal.ofReal B)
    (fun V => ∀ r ∈ Icc a b, unweightedNorm ⊤ 2 (V r) ≤ ENNReal.ofReal B)
    fun V => ∀ r ∈ Icc a b, unweightedNorm ⊤ 2 (V r) ≤ ENNReal.ofReal B

end Arrays

/-- The continuity of the seven paths for `dx` and for `dμ = √det g(t₀,x) dx`, which represents the
volume of every leaf. -/
def ContinuityStatement (C : Setting I g t) : Prop :=
  ∀ (a b : ℝ) (N : NormalProduct C a b) (Λ c : ℝ), Pointwise N Λ c → InputPaths N →
    Outputs N (fun p V => LpPath (Icc a b) p volume V) ∧
    ∀ t₀ ∈ Icc a b, Outputs N (fun p V =>
      LpPath (Icc a b) p (densityMeasure fun x => N.chart.ρ (t₀,x)) V) ∧
        ∀ (s : ℝ) (hs : s ∈ Icc a b), Harmonic.volumeMeasure (N.chart.leaf_riemannian (N.mem hs)) =
          densityMeasure fun x => N.chart.ρ (t₀,x)

/-- The bound for one setting. In the theorem M is chosen before the setting. -/
def BoundStatement (C : Setting I g t) (Λ c B K : ℝ) : Prop :=
  ∀ (a b : ℝ) (N : NormalProduct C a b), Pointwise N Λ c → InputPaths N → InputBounds N B →
    outputSum N volume ≤ ENNReal.ofReal K ∧
    ∀ t₀ ∈ Icc a b, outputSum N (densityMeasure fun x => N.chart.ρ (t₀,x)) ≤ ENNReal.ofReal K

end Curvature.Connection.Temporal.Continuity
