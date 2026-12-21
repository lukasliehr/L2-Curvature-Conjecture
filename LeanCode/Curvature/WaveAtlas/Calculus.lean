import Curvature.Einstein.Matrix
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Graph calculus on real normed spaces

Remark `st:fd030-1:calculus`. The finite Euclidean arrays used in the
chain and product rules can have arbitrary index sets. Matrix inversion
and the geometric series use the Euclidean operator norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem chain {a : E → F} {b : F → G} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b (a x)) :
    fderiv ℝ (b ∘ a) x = (fderiv ℝ b (a x)).comp (fderiv ℝ a x) :=
  (hb.hasFDerivAt.comp x ha.hasFDerivAt).fderiv

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) (u h : E) (v k : F) :
    fderiv ℝ (fun z : E × F => L z.1 z.2) (u,v) (h,k) = L h v + L u k := by
  rw [(L.hasFDerivAt_of_bilinear hasFDerivAt_fst hasFDerivAt_snd).fderiv]
  exact add_comm _ _

theorem complete {B : Type*} [MeasurableSpace B] (μ : Measure B) [FiniteDimensional ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : CompleteSpace (Lp E p μ) := by
  letI := FiniteDimensional.complete ℝ E
  infer_instance

theorem supremum {S : Set ℝ} (hn : S.Nonempty) (hb : BddAbove S) :
    (∀ x ∈ S, x ≤ sSup S) ∧ (∀ b, (∀ x ∈ S, x ≤ b) → sSup S ≤ b) ∧
      ∀ t < sSup S, ∃ x ∈ S, t < x :=
  ⟨fun _ => le_csSup hb,fun _ => csSup_le hn,fun _ => exists_lt_of_lt_csSup hn⟩

theorem inverse {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    CompleteSpace (Matrix ι ι ℝ) ∧
    (‖A‖ < 1 → Summable (fun n : ℕ => A ^ n)) ∧
    (IsUnit A → ContDiffAt ℝ ∞ (fun B : Matrix ι ι ℝ => B⁻¹) A) :=
  ⟨inferInstance,summable_geometric_of_norm_lt_one,fun h =>
    (Einstein.matrix_inverse_differential
      (isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp h))).1⟩

theorem inverse_sqrt {s : ℝ} (h : 0 < s) : ContDiffAt ℝ ∞ (fun x => (Real.sqrt x)⁻¹) s :=
  (Real.contDiffAt_sqrt h.ne').inv (Real.sqrt_pos.mpr h).ne'

omit [NormedSpace ℝ F] in
theorem compact_bound [FiniteDimensional ℝ E] {S : Set E} (hc : IsClosed S)
    (hb : Bornology.IsBounded S) :
    IsCompact S ∧ ∀ f : E → F, ContinuousOn f S → BddAbove ((fun x => ‖f x‖) '' S) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hk := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc,hb⟩
  exact ⟨hk,fun _ h => hk.bddAbove_image h.norm⟩

end Curvature.WaveAtlas.Calculus
