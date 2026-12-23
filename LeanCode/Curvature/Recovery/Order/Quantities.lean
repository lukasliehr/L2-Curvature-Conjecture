import Curvature.Recovery.CapSetting
import Curvature.Recovery.Order.Cut
import Curvature.Recovery.Setting.Bounds

/-!
# The quantities of each order on a cut

Definition `st:universal-order:setting` (2), the quantities over a nonempty closed interval of
times which do not involve the null faces. All of them take values in `[0,∞]`, and an integral over
a single time is zero. The low bounds (LB1) hold on every leaf and (LB3) are the integrals in time.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open LapseWords (dW)
open DivCurl (arrayNorm)
open Harmonic (X)
open SliceMeasurable (timeMeasure)

section Arrays

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ : Type*}

/-- The entries `k_ij` of the second fundamental form. In the orthonormal frame their square sum
is the square of the length of the tensor. -/
def secondField (p : M) (a : Fin 3 × Fin 3) : ℝ := C.k a.1 a.2 p

theorem secondField_smooth : SmoothArray I (secondField C) := fun a => C.smooth_k a.1 a.2

/-- The array `□(d^W U)` of the wave operators of the derivatives along one word. -/
def waveWord (U : M → κ → ℝ) (W : List (Fin 3)) (p : M) (b : κ) : ℝ :=
  C.box (dW C W fun q => U q b) p

end Arrays

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (K : ClosedCut J) (B : Cartan.Potential I M)
  {κ : Type*} [Fintype κ]

namespace FramedSlab

/-! ### The quantities -/

/-- `N_m`, the sum of the suprema over the cut of the jets of `𝐑, A, TA, B, TB`. -/
def sizeN (m : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range (m + 1), ⨆ s : K.interval,
  ((h.over K).slice 2 (jet C i (curvatureField C)) s +
    (h.over K).slice 2 (jet C (i + 1) (spatialField C)) s +
    (h.over K).slice 2 (jet C i (time C (spatialField C))) s +
    (h.over K).slice 2 (jet C (i + 2) (matrices B.B)) s +
    (h.over K).slice 2 (jet C (i + 1) (time C (matrices B.B))) s)

/-- `D_m = D_m(a)`, the covariant size at the left end `a` of the cut. The size `D_m(s)` at another
time is `geometricSize ε m s`. -/
def sizeD (ε : ℝ) (m : ℕ) : ℝ≥0∞ := h.geometricSize ε m K.start

/-- `S_m = ‖d^(m+1) B‖_{L²L⁷}`. -/
def sizeS (m : ℕ) : ℝ≥0∞ := (h.over K).mixed 2 7 (jet C (m + 1) (matrices B.B))

/-- `J_m = ∑ ‖dF_W‖_{L²}` over the words `W` of length `m`, where `F_W = □(d^W B)`. -/
def sizeJ (m : ℕ) : ℝ≥0∞ :=
  ∑ w : Fin m → Fin 3, (h.over K).bulk (grad C (waveWord C (matrices B.B) (List.ofFn w)))

/-- `K₀ = ‖E₀‖_{L²L^∞}`. -/
def sizeK : ℝ≥0∞ := (h.over K).mixed 2 ⊤ (curlError C B.B)

/-- `‖d^(m-1) z‖_{L²L⁶} + ‖d^m z‖_{L²(L² ∩ L³)}` for an array `z` and `m ≥ 1`. -/
def sizeV (z : M → κ → ℝ) (m : ℕ) : ℝ≥0∞ :=
  (h.over K).mixed 2 6 (jet C (m - 1) z) + (h.over K).mixedMeet (jet C m z) 2 [2,3]

/-- `V_m`, the size of `z = TA₀`. -/
abbrev sizeV₀ (m : ℕ) : ℝ≥0∞ := h.sizeV K (time C (temporalField C)) m

/-- `M_m = εN_m + εD_m(a) + ε²`. -/
def sizeM (ε : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ε * h.sizeN K B m + ENNReal.ofReal ε * h.sizeD K ε m + ENNReal.ofReal (ε ^ 2)

/-! ### First properties -/

variable {K B}

theorem sizeN_mono : Monotone (h.sizeN K B) := fun m m' hm =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem sizeD_mono (ε : ℝ) : Monotone (h.sizeD K ε) := fun _ _ hm =>
  add_le_add_right (IsRiemannian.intrinsicSize_mono _ _ hm) _

theorem le_sizeD (ε : ℝ) (m : ℕ) : ENNReal.ofReal ε ≤ h.sizeD K ε m := le_self_add

/-- The five leaf norms in `N_m` at one time of the cut. -/
theorem slice_le_sizeN {i m : ℕ} (hi : i ≤ m) (s : K.interval) :
    (h.over K).slice 2 (jet C i (curvatureField C)) s +
      (h.over K).slice 2 (jet C (i + 1) (spatialField C)) s +
      (h.over K).slice 2 (jet C i (time C (spatialField C))) s +
      (h.over K).slice 2 (jet C (i + 2) (matrices B.B)) s +
      (h.over K).slice 2 (jet C (i + 1) (time C (matrices B.B))) s ≤ h.sizeN K B m :=
  (le_iSup (fun s : K.interval => (h.over K).slice 2 (jet C i (curvatureField C)) s +
      (h.over K).slice 2 (jet C (i + 1) (spatialField C)) s +
      (h.over K).slice 2 (jet C i (time C (spatialField C))) s +
      (h.over K).slice 2 (jet C (i + 2) (matrices B.B)) s +
      (h.over K).slice 2 (jet C (i + 1) (time C (matrices B.B))) s) s).trans
    (Finset.single_le_sum (f := fun i => ⨆ s : K.interval,
      ((h.over K).slice 2 (jet C i (curvatureField C)) s +
        (h.over K).slice 2 (jet C (i + 1) (spatialField C)) s +
        (h.over K).slice 2 (jet C i (time C (spatialField C))) s +
        (h.over K).slice 2 (jet C (i + 2) (matrices B.B)) s +
        (h.over K).slice 2 (jet C (i + 1) (time C (matrices B.B))) s))
      (fun _ _ => zero_le) (Finset.mem_range_succ_iff.mpr hi))

/-- On a single time the integrals `S_m, J_m, K₀, V_m` vanish. -/
theorem sizes_point (s : J) (z : M → κ → ℝ) (m : ℕ) :
    h.sizeS (.point s) B m = 0 ∧ h.sizeJ (.point s) B m = 0 ∧ h.sizeK (.point s) B = 0 ∧
      h.sizeV (.point s) z m = 0 := by
  have ht : timeMeasure (ClosedCut.point s).interval = 0 :=
    Leaves.time_single (ClosedCut.point_not_long s)
  refine ⟨(h.over_point s _ _ _).1,?_,(h.over_point s _ _ _).1,?_⟩
  · exact Finset.sum_eq_zero fun w _ => (h.over_point s 2 2 _).2
  · rw [sizeV,(h.over_point s 2 6 _).1,zero_add,Leaves.mixedMeet,ht,eLpNorm_measure_zero]

/-! ### The low bounds -/

/-- The bounds (LB1) on every leaf with the constant `K` and the size `ε`. -/
structure LeafBounds (B : Cartan.Potential I M) (K ε : ℝ) : Prop where
  /-- first line -/
  connection : ∀ s, h.leaves.meet (spatialField C) [2,6] s +
      h.leaves.meet (connectionField C) [4,6] s + h.leaves.meet (accelerationField C) [3,6] s +
      h.leaves.meet (secondField C) [3,6] s ≤ ENNReal.ofReal (K * ε)
  /-- second line -/
  energy : ∀ s, h.leaves.slice 2 (curvatureField C) s + h.leaves.slice 2 (grad C (spatialField C)) s
      + h.leaves.slice 2 (time C (spatialField C)) s +
      h.leaves.slice 2 (jet C 2 (matrices B.B)) s +
      h.leaves.slice 2 (grad C (time C (matrices B.B))) s +
      h.leaves.meet (grad C (matrices B.B)) [2,6] s + h.leaves.slice 6 (time C (matrices B.B)) s ≤
    ENNReal.ofReal (K * ε)
  /-- third line -/
  error : ∀ s, h.leaves.meet (grad C (curlError C B.B)) [2,3] s ≤ ENNReal.ofReal (K * ε ^ 2)
  temporal : ∀ s, h.leaves.slice 3 (grad C (temporalField C)) s ≤ ENNReal.ofReal (K * ε)
  acceleration : ∀ s, h.leaves.slice ⊤ (accelerationField C) s ≤ ENNReal.ofReal (K * ε)

/-- The bounds (LB3) in `L²` of time with the constant `K` and the size `ε`. -/
structure TimeBounds (B : Cartan.Potential I M) (K ε : ℝ) : Prop where
  field : h.leaves.mixed 2 ⊤ (temporalField C) + h.leaves.mixed 2 7 (grad C (matrices B.B)) ≤
    ENNReal.ofReal (K * ε)
  error : h.leaves.mixed 2 ⊤ (curlError C B.B) ≤ ENNReal.ofReal (K * ε ^ 2)

end FramedSlab

end Curvature.Recovery
