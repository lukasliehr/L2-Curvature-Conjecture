import Curvature.Recovery.Setting.Inputs
import Curvature.Recovery.Setting.Potential

/-!
# The low bounds and the complete setting

Item (5) of `st:remainder-flux:setting` and the definition as a whole. The arrays are the spatial
connection `A`, its temporal component `A₀`, the full connection `𝒜`, the curvature `𝐑`, the
acceleration `a = ∇ log n` and the normal derivative `T n` of the lapse. All five bounds are
inequalities of extended norms, so they contain the finiteness of every term. The setting consists
of the framed slab, the potential, the low bounds at `(C₀, ε)` and the leafwise inputs with `C₀`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Harmonic (X)

/-! ### The arrays of the setting -/

section Fields

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The spatial connection `A = (A₁,A₂,A₃)`. -/
def spatialField : M → Fin 3 × Fin 4 × Fin 4 → ℝ := matrices C.spatialA

/-- The temporal connection matrix `A₀`. -/
def temporalField : M → Unit × Fin 4 × Fin 4 → ℝ := matrices fun _ => C.A 0

/-- The full connection `𝒜 = (A₀,A)`. -/
def connectionField : M → Fin 4 × Fin 4 × Fin 4 → ℝ := matrices C.A

/-- The curvature matrices `𝐑 = (F_{μν})`. -/
def curvatureField : M → (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ :=
  matrices fun a : Fin 4 × Fin 4 => C.F a.1 a.2

/-- The acceleration `a = ∇ log n`. -/
def accelerationField (p : M) (i : Fin 3) : ℝ := C.a i p

/-- The normal derivative `T n` of the lapse. -/
def lapseField : M → Unit → ℝ := single (C.T (lapse I g t))

theorem fields_smooth : SmoothArray I (spatialField C) ∧ SmoothArray I (temporalField C) ∧
    SmoothArray I (connectionField C) ∧ SmoothArray I (curvatureField C) ∧
    SmoothArray I (accelerationField C) ∧ SmoothArray I (lapseField C) :=
  ⟨fun a => C.smooth_A a.1.succ a.2.1 a.2.2,fun a => C.smooth_A 0 a.2.1 a.2.2,
    fun a => C.smooth_A a.1 a.2.1 a.2.2,fun a => C.smooth_F a.1.1 a.1.2 a.2.1 a.2.2,
    fun i => C.smooth_a i,fun _ =>
      (C.metric.toSmoothMetric.smooth_lapse C.clock C.timelike).directional (C.smooth 0)⟩

end Fields

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j)

/-! ### The low bounds -/

/-- The low bounds (L1)-(L5) of `st:remainder-flux:setting` at `(K,ε)`. -/
structure LowBounds (B : Cartan.Potential I M) (K ε : ℝ) : Prop where
  /-- (L1) -/
  connection : h.leaves.sup 2 (spatialField C) + h.leaves.sup 6 (spatialField C) +
      h.leaves.sup 2 (full C (spatialField C)) + h.leaves.sup 2 (curvatureField C) ≤
    ENNReal.ofReal (K * ε)
  /-- (L2), first line -/
  temporal : h.leaves.sup 4 (temporalField C) + h.leaves.sup 6 (temporalField C) +
      h.leaves.mixed 2 ⊤ (temporalField C) +
      h.leaves.mixed 2 (42/13) (time C (temporalField C)) ≤ ENNReal.ofReal (K * ε)
  /-- (L2), second line -/
  temporal_grad : h.leaves.sup 2 (grad C (temporalField C)) +
      h.leaves.sup 3 (grad C (temporalField C)) +
      h.leaves.sup (3/2) (jet C 2 (temporalField C)) ≤ ENNReal.ofReal (K * ε ^ 2)
  /-- (L3), the range of the lapse -/
  lapse : ∀ s x, Curvature.lapse I g t (j s x) ∈ Icc (1/2) (3/2)
  /-- (L3), the acceleration and the lapse -/
  acceleration : h.leaves.total (accelerationField C) + h.leaves.sup 2 (accelerationField C) +
      h.leaves.sup 3 (time C (accelerationField C)) +
      (h.leaves.sup 2 (grad C (lapseField C)) + h.leaves.sup 3 (grad C (lapseField C))) ≤
    ENNReal.ofReal (K * ε)
  /-- (L4) -/
  potential : h.leaves.sup 2 (grad C (matrices B.B)) + h.leaves.sup 6 (grad C (matrices B.B)) +
      h.leaves.sup 6 (time C (matrices B.B)) + h.leaves.sup 2 (jet C 2 (matrices B.B)) +
      h.leaves.sup 2 (grad C (time C (matrices B.B))) ≤ ENNReal.ofReal (K * ε)
  /-- (L5) -/
  remainder : h.leaves.sup 2 (grad C (curlError C B.B)) +
      h.leaves.sup 3 (grad C (curlError C B.B)) +
      h.leaves.sup (3/2) (jet C 2 (curlError C B.B)) ≤ ENNReal.ofReal (K * ε ^ 2)

/-! ### The complete setting -/

/-- The definition `st:remainder-flux:setting` with the constant `K = C₀` and the size `ε`. -/
structure RemainderSetting (B : Cartan.Potential I M) (K ε : ℝ) : Prop where
  constant : 1 ≤ K
  positive : 0 < ε
  small : ε ≤ 1
  potential : h.IsPotential B
  low : LowBounds h B K ε
  inputs : ∀ s, LeafInputs (C.spatial (h.level s)) (spatialFrame C (h.level s)) K

end Curvature.Recovery
