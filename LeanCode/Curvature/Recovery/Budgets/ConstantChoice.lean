import Curvature.LowReference.LowEstimates
import Curvature.Recovery.Budgets.LeafScalar
import Curvature.Recovery.Remainder.Interval

/-!
# The choice of the constants of the intrinsic budgets

For Theorem `st:a20-reference-budgets:main`. The low estimates and the two estimates of an order
are monotone in their constants. The constants `C_m`, `m ≥ 1`, are defined by recursion on finite
tuples, starting with the empty one. At every step the new constant depends only on the constants
already chosen, and no datum enters.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

/-! ### Monotonicity of the low estimates -/

namespace Curvature.LowReference

open Connection (Setting)
open Recovery

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t}

private theorem factor_mono {K K' x : ℝ} (hK : K ≤ K') (hx : 0 ≤ x) :
    ENNReal.ofReal (K * x) ≤ ENNReal.ofReal (K' * x) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK hx)

theorem ProductEstimates.mono {a b Λ : ℝ} {P : FramedProduct C a b Λ} {K K' η : ℝ}
    (h : ProductEstimates P K η) (hK : K ≤ K') (hη : 0 ≤ η) : ProductEstimates P K' η where
  leaf s := (h.leaf s).trans (factor_mono hK hη)
  temporal s := (h.temporal s).trans (factor_mono hK (sq_nonneg η))
  mixed := h.mixed.trans (factor_mono hK (sq_nonneg η))

theorem WaveEstimates.mono {a b Λ : ℝ} {P : FramedProduct C a b Λ} {B : Cartan.Potential I M}
    {K K' η : ℝ} (h : WaveEstimates P B K η) (hK : K ≤ K') (hη : 0 ≤ η) :
    WaveEstimates P B K' η where
  leaf s := (h.leaf s).trans (factor_mono hK hη)
  error s := (h.error s).trans (factor_mono hK (sq_nonneg η))
  entry c := (h.entry c).trans (factor_mono hK hη)
  energy := h.energy.trans (factor_mono hK hη)
  wave := h.wave.trans (factor_mono hK (sq_nonneg η))
  scalar := h.scalar.trans (factor_mono hK hη)

/-- The low estimates of `st:fd179-1:low` hold with every larger constant. -/
theorem LowEstimates.mono {S : ℝ} {P : FramedProduct C 0 S 2} {B : Cartan.Potential I M}
    {Φ : FaceFamily I g t} {K K' η : ℝ} (h : LowEstimates P B Φ K η) (hK : K ≤ K') :
    LowEstimates P B Φ K' η where
  positive := h.positive
  small := h.small
  one_le := h.one_le.trans hK
  normalized := h.normalized
  faces := h.faces
  product := h.product.mono hK h.positive.le
  wave := h.wave.mono hK h.positive.le
  leaf s := Budgets.leafEstimates_mono hK (h.leaf s)

end Curvature.LowReference

/-! ### Monotonicity of the estimates of an order -/

namespace Curvature.Recovery

open Connection (Setting)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} [MeasurableSpace M] {S : ℝ} {P : FramedProduct C 0 S 2}
  {B : Cartan.Potential I M} {Φ : FaceFamily I g t} {W : CutData P B Φ} {η : ℝ}

theorem OrderEstimates.mono {c c' : ℝ} {j : ℕ} {K : ClosedCut P.J} {hK : K.left < K.right}
    (h : OrderEstimates P W η c j K hK) (hc : c ≤ c') (hη : 0 ≤ η) :
    OrderEstimates P W η c' j K hK where
  fields := h.fields.trans (by gcongr)
  forcing := h.forcing.trans (by gcongr)

end Curvature.Recovery

/-! ### Recursion on finite tuples -/

namespace Curvature.Recovery.Budgets

/-- A finite tuple below `m`, extended by one -/
private def extended (m : ℕ) (f : ∀ j, j < m → {c : ℝ // 1 ≤ c}) (j : ℕ) : ℝ :=
  if hj : j < m then (f j hj).1 else 1

private theorem extended_of {m : ℕ} (f : ∀ j, j < m → {c : ℝ // 1 ≤ c}) {j : ℕ} (hj : j < m) :
    extended m f j = (f j hj).1 := dif_pos hj

private theorem one_le_extended (m : ℕ) (f : ∀ j, j < m → {c : ℝ // 1 ≤ c}) (j : ℕ) :
    1 ≤ extended m f j := by
  unfold extended
  split_ifs with hj
  · exact (f j hj).2
  · exact le_rfl

/-- A sequence of constants `C_m ≥ 1`, `m ≥ 1`, defined by recursion. If for every finite tuple
`C_1,…,C_(m-1)` there is an admissible next constant, whose property depends only on this tuple,
then there is one sequence with the property at every order. -/
theorem exists_sequence {Q : ℕ → (ℕ → ℝ) → ℝ → Prop}
    (h : ∀ m, 1 ≤ m → ∀ Cj : ℕ → ℝ, (∀ j, 1 ≤ j → j < m → 1 ≤ Cj j) →
      ∃ c, 1 ≤ c ∧ ∀ Cj' : ℕ → ℝ, (∀ j, 1 ≤ j → j < m → Cj' j = Cj j) → Q m Cj' c) :
    ∃ Cm : ℕ → ℝ, (∀ m, 1 ≤ m → 1 ≤ Cm m) ∧ ∀ m, 1 ≤ m → Q m Cm (Cm m) := by
  have key (m : ℕ) (f : ∀ j, j < m → {c : ℝ // 1 ≤ c}) : ∃ c : {c : ℝ // 1 ≤ c}, 1 ≤ m →
      ∀ Cj' : ℕ → ℝ, (∀ j, 1 ≤ j → j < m → Cj' j = extended m f j) → Q m Cj' c.1 := by
    by_cases hm : 1 ≤ m
    · obtain ⟨c,hc,h'⟩ := h m hm (extended m f) fun j _ _ => one_le_extended m f j
      exact ⟨⟨c,hc⟩,fun _ => h'⟩
    · exact ⟨⟨1,le_rfl⟩,fun h => absurd h hm⟩
  choose next hnext using key
  let Cm : ℕ → {c : ℝ // 1 ≤ c} := (wellFounded_lt (α := ℕ)).fix next
  have hCm (m : ℕ) : Cm m = next m fun j _ => Cm j := WellFounded.fix_eq _ next m
  refine ⟨fun m => (Cm m).1,fun m _ => (Cm m).2,fun m hm => ?_⟩
  have hq := hnext m (fun j _ => Cm j) hm (fun j => (Cm j).1)
    fun j _ hj => (extended_of (fun j _ => Cm j) hj).symm
  exact Eq.mp (congrArg (fun c : {c : ℝ // 1 ≤ c} => Q m (fun j => (Cm j).1) c.1) (hCm m).symm) hq

end Curvature.Recovery.Budgets
