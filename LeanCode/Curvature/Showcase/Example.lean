import Curvature.Showcase.Example.Causal

/-!
# Flat space as an example for the showcase

Euclidean three-space with `k = 0` is an asymptotically flat datum of the showcase. All its sizes
vanish and its volume radius is the volume `4/3 π` of the unit ball. Minkowski space is a
development of this datum on every time interval, without curvature. In particular the hypotheses of
the bounded `L²` curvature theorem can be satisfied. All quantities are computed from the
definitions of the showcase, without the rest of the library.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal Real Topology

noncomputable section

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

/-! ## The initial data -/

theorem L2_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    [MeasurableSpace S] (g : Metric S) {F : S → ℝ} (h : ∀ x, F x = 0) : L2 g F = 0 := by
  simp [L2, h]

theorem flat_const (x y : E3) : (inChart (chartAt E3 x) flatMetric).g y = 1 := comp_flat rfl y

theorem flat_ricciSq (x : E3) (j : ℕ) : ricciSq flatMetric x j = 0 :=
  (congrArg (normSq _) (congrFun (LocalMetric.nablas_Ric_of_const (flat_const x) j) _)).trans
    (normSq_zero _)

theorem flat_tensorSq (x : E3) (j : ℕ) : tensorSq flatMetric 0 x j = 0 :=
  (congrArg (normSq _) (congrFun (LocalMetric.nablas_zero _ j) _)).trans (normSq_zero _)

/-- The trace of the zero tensor vanishes. -/
theorem LocalMetric.tr_zero {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℕ} (P : LocalMetric ι V) :
    P.tr (0 : V → (Fin (r + 2) → ι) → ℝ) = 0 := by
  funext x a
  simp only [tr, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Euclidean three-space with `k = 0`. -/
def flatData : InitialData.{0} where
  S := E3
  g := flatMetric
  k := 0
  smooth _ _ _ := contDiffOn_const
  symmetric _ _ _ := rfl
  complete := complete_flat
  maximal x := congrFun₂ (LocalMetric.tr_zero (r := 0) (inChart (chartAt E3 x) flatMetric)) _ _
  hamiltonian x := by
    rw [flat_tensorSq, scalar, LocalMetric.Ric_of_const (flat_const x)]
    exact congrFun₂ (LocalMetric.tr_zero (r := 0) _) _ _
  momentum x := by
    have hn := LocalMetric.nablas_zero (inChart (chartAt E3 x) flatMetric) (r := 2) 1
    exact (congrArg (fun F => (inChart (chartAt E3 x) flatMetric).tr F (chartAt E3 x x)) hn).trans
      (congrFun (LocalMetric.tr_zero (r := 1) _) _)

/-- The end is `{|y| > 1}` with the coordinates of `E3`. -/
theorem flatData_asymptoticallyFlat : flatData.AsymptoticallyFlat := ⟨flatEnd, isEnd_flat⟩

/-- All sizes of the flat datum vanish. -/
theorem flatData_size (m : ℕ) : flatData.size m = 0 :=
  Finset.sum_eq_zero fun j _ => add_eq_zero.mpr
    ⟨L2_eq_zero _ fun x => flat_ricciSq x j, L2_eq_zero _ fun x => flat_tensorSq x (j + 1)⟩

/-- The volume radius of Euclidean space is the volume of the unit ball. -/
theorem flatData_radius : volumeRadius flatData.g = .ofReal (4 / 3 * π) := volumeRadius_flat

/-! ## Minkowski space -/

/-- The components of the Minkowski metric are constant. -/
theorem minkowski_const (T : ℝ) (x : E3) (z : ℝ × E3) :
    (spacetimeMetric (fun _ _ => 1) (fun _ => flatMetric) T (chartAt E3 x)).g z =
      .fromBlocks (.of fun _ _ => -1 ^ 2) 0 0 1 :=
  congrArg (Matrix.fromBlocks _ 0 0) (comp_flat rfl z.2)

/-- Minkowski space with the slices `t = const`. -/
def minkowski {T : ℝ} (hT : 0 < T) : Development flatData T where
  n _ _ := 1
  g _ := flatMetric
  k _ := 0
  pos := hT
  smooth_n _ := contDiffOn_const
  smooth_g _ i j := contDiffOn_const.congr fun z _ => congrFun₂ (comp_flat rfl z.2) i j
  positive _ _ _ := one_pos
  second_form t _ _ _ _ := (hasDerivWithinAt_const t _ _).congr_deriv (mul_zero _).symm
  vacuum _ _ x _ := congrFun₂ (LocalMetric.Ric_of_const (minkowski_const T x)) _ _
  maximal _ _ := flatData.maximal
  initial := ⟨rfl, rfl⟩
  complete _ _ := complete_flat
  cauchy _ _ _ _ hab _ hx := causal_limits hx hab
  lapse _ _ := tendsto_const_nhds
  flat _ _ := ⟨1, one_pos, flatFamily (isCompact_Icc.inter isCompact_Icc)⟩

/-- All derivatives of the curvature of Minkowski space vanish. -/
theorem minkowski_curvature {T : ℝ} (hT : 0 < T) (j : ℕ) (t : ℝ) :
    (minkowski hT).curvature j t = 0 :=
  L2_eq_zero _ fun x => (congrArg (normSq _)
    (congrFun (LocalMetric.nablas_Riem_of_const (minkowski_const T x) j) _)).trans (normSq_zero _)

/-- All derivatives of the second fundamental form of the slices vanish. -/
theorem minkowski_secondForm {T : ℝ} (hT : 0 < T) (j : ℕ) (t : ℝ) :
    (minkowski hT).secondForm j t = 0 := L2_eq_zero _ fun x => flat_tensorSq x j

/-! ## The hypotheses of the theorem -/

/-- The flat datum satisfies every hypothesis of `BoundedCurvature`, for every bound `M` and every
`ν` up to the volume of the unit ball. With the development `minkowski` this also covers the
hypotheses of `GivenDevelopment`. -/
theorem flatData_hypotheses (M ν : ℝ≥0) (hν : ν ≤ 4 / 3 * π) :
    flatData.AsymptoticallyFlat ∧ (∀ m, flatData.size m < ⊤) ∧ flatData.size 0 ≤ M ∧
      ν ≤ volumeRadius flatData.g := by
  refine ⟨flatData_asymptoticallyFlat, fun m => ?_, ?_, ?_⟩
  · rw [flatData_size]
    exact ENNReal.zero_lt_top
  · rw [flatData_size]
    exact zero_le
  · rw [flatData_radius, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hν

end Curvature.Showcase
