import Curvature.Recovery.Remainder.ForcingData

/-!
# Consequences of the estimates of an order and of the low estimates on cuts

For Theorem `st:a20-reference-budgets:main`. The bounds of order zero hold on every closed cut with
the right sides `C η` and `C η²`, since all their norms are monotone in the cut. The first estimate
of an order `m ≥ 1` bounds `N_m`, `P_m` and `D_m(s)`, and therefore `M_m = ηN_m + ηD_m(a) + η²` by
`(c + 2) η D_m(a)`, because `η ≤ D_m(a)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open LowReference (LowEstimates scalarSource whole whole_mixed)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} [MeasurableSpace M] {S : ℝ} {P : FramedProduct C 0 S 2}
  {B : Cartan.Potential I M} {Φ : FaceFamily I g t} {c η : ℝ}

/-- One summand is at most the whole sum in `[0,∞]`. -/
local macro "summand" : tactic => `(tactic| repeat first
  | with_reducible exact le_rfl
  | with_reducible_and_instances exact le_add_self
  | refine le_trans ?_ le_self_add)

/-! ### Order zero -/

namespace Budgets

omit [MeasurableSpace M] in
/-- `D_0(s) ≤ C_l η` on every leaf -/
theorem low_geometric (h : LowEstimates P B Φ c η) (s : P.J) :
    P.slab.geometricSize η 0 s ≤ ENNReal.ofReal (c * η) :=
  le_trans (by summand) (h.product.leaf s)

omit [MeasurableSpace M] in
/-- The bounds of order zero for the fields, the energies, the budget and the cap sizes -/
theorem low_zero (h : LowEstimates P B Φ c η) (K : ClosedCut P.J) {e : ℝ≥0∞} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (he : e ≤ ENNReal.ofReal (c₀ * η)) : P.slab.sizeN K B 0 + e +
      ⨆ s : K.interval, P.slab.geometricSize η 0 (K.interval.inclusion K.subset s) ≤
        ENNReal.ofReal ((2 * c + c₀) * η) := by
  have h₀ : 0 ≤ c * η := mul_nonneg (zero_le_one.trans h.one_le) h.positive.le
  have h₁ : 0 ≤ c₀ * η := mul_nonneg hc₀ h.positive.le
  refine (add_le_add (add_le_add ((sizeN_whole P B K 0).trans (le_self_add.trans h.wave.energy)) he)
    (iSup_le fun s => low_geometric h _)).trans_eq ?_
  rw [← ENNReal.ofReal_add h₀ h₁,← ENNReal.ofReal_add (add_nonneg h₀ h₁) h₀]
  ring_nf

omit [MeasurableSpace M] in
/-- The norm `‖dG‖_{L²(dV)}` on a cut is `J_0`. -/
theorem bulk_gradient (P : FramedProduct C 0 S 2) (B : Cartan.Potential I M) (K : ClosedCut P.J) :
    (P.slab.over K).bulk (grad C (waveField C (matrices B.B))) = P.slab.sizeJ K B 0 := by
  rw [FramedSlab.sizeJ,Fintype.sum_unique,List.ofFn_zero]

/-- The bounds of order zero for the sources -/
theorem low_sources [BorelSpace M] (h : LowEstimates P B Φ c η) (K : ClosedCut P.J) :
    P.slab.sizeK K B + P.slab.sizeJ K B 0 +
      (P.slab.over K).mixed 2 6 (waveField C (matrices B.B)) ≤ ENNReal.ofReal (c * η ^ 2) := by
  haveI := P.secondCountable
  refine le_trans (add_le_add (add_le_add ?_ (P.slab.sizeJ_nested P.long K.subset B 0))
    (P.slab.leaves.mixed_cut_le (K := K.interval) K.subset 2 6 _)) h.wave.wave
  rw [FramedSlab.sizeK,FramedSlab.sizeK,whole_mixed]
  exact P.slab.leaves.mixed_cut_le (K := K.interval) K.subset _ _ _

omit [MeasurableSpace M] in
/-- The bound of `H_sc` in `L^∞L²` on a cut -/
theorem low_scalar (h : LowEstimates P B Φ c η) (K : ClosedCut P.J) :
    (P.slab.over K).sup 2 (scalarSource C B) ≤ ENNReal.ofReal (c * η) :=
  (P.slab.leaves.sup_cut (K := K.interval) K.subset 2 _).trans h.wave.scalar

end Budgets

/-! ### Positive orders -/

namespace OrderEstimates

variable {W : CutData P B Φ} {m : ℕ} {K : ClosedCut P.J} {hK : K.left < K.right}
  (h : OrderEstimates P W η c m K hK)
include h

theorem fields_le : P.slab.sizeN K B m ≤ ENNReal.ofReal c * P.slab.sizeD K η m :=
  le_trans (by summand) h.fields

theorem budget_le : FramedSlab.sizeP (some (W K hK m)) ≤
    ENNReal.ofReal c * P.slab.sizeD K η m := le_trans (by summand) h.fields

theorem leaf_le (s : K.interval) : P.slab.geometricSize η m (K.interval.inclusion K.subset s) ≤
    ENNReal.ofReal c * P.slab.sizeD K η m :=
  (le_iSup (fun s : K.interval => P.slab.geometricSize η m (K.interval.inclusion K.subset s))
    s).trans (le_add_self.trans h.fields)

/-- `M_m = ηN_m + ηD_m(a) + η² ≤ (c+2) η D_m(a)` -/
theorem mixed_le (hc : 0 ≤ c) (hη : 0 ≤ η) {c' : ℝ} (hle : c + 2 ≤ c') :
    P.slab.sizeM K B η m ≤ ENNReal.ofReal (c' * η) * P.slab.sizeD K η m := by
  have h₂ : ENNReal.ofReal (η ^ 2) ≤ ENNReal.ofReal η * P.slab.sizeD K η m := by
    rw [sq,ENNReal.ofReal_mul hη]
    exact mul_le_mul_right (P.slab.le_sizeD η m) _
  calc P.slab.sizeM K B η m ≤ ENNReal.ofReal η * (ENNReal.ofReal c * P.slab.sizeD K η m) +
        ENNReal.ofReal η * P.slab.sizeD K η m + ENNReal.ofReal η * P.slab.sizeD K η m :=
        add_le_add (add_le_add (mul_le_mul_right h.fields_le _) le_rfl) h₂
    _ = ENNReal.ofReal ((c + 2) * η) * P.slab.sizeD K η m := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add hc zero_le_two,
          ENNReal.ofReal_ofNat]
        ring
    _ ≤ _ := by gcongr

end OrderEstimates

end Curvature.Recovery
