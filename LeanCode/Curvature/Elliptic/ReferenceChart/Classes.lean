import Curvature.Elliptic.ReferenceChart.Spaces
import Curvature.Analysis.TimeDerivative

/-!
# Real chart classes and the time convention

For `st:fd038-2:conventions` use the closed graph of weak derivatives
with the sum norm on its entries. Each spatial norm and all of its
derivatives use the same Borel classes. At a time face, differentiation
in the Banach space is taken from within the stated interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Elliptic.ReferenceChart

open Weighted (JetIndex derivative)
open Connection.Buffer (Tuple H zero)

abbrev L (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] := Lp E p (volume : Measure Point)

abbrev Cb (E : Type*) [NormedAddCommGroup E] := Point →ᵇ E

abbrev Space (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := ↥(H m E)

def TimeRegular {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : ℝ) (j : ℕ∞) (u : ℝ → Y) : Prop :=
  a < b ∧ ContDiffOn ℝ j u (Icc a b)

theorem time_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b : ℝ} {j : ℕ∞} {u : ℝ → Y} (hab : a < b) :
    TimeRegular a b j u ↔ ∃ U, Time.IsJet (Icc a b) j u U :=
  (and_iff_right hab).trans (Time.contDiffOn_iff_jet (uniqueDiffOn_Icc hab))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {f : Field E}

theorem Mem.exists_class (hf : Mem m f) : ∃ u : Space m E, ⇑(H.value m u) =ᵐ[volume] f := by
  let v : Tuple m (L2Field E) := WithLp.toLp 1 fun α => (hf.partial_mem α).toLp _
  have he (α : JetIndex m) : ⇑(v α) =ᵐ[volume] derivative ⊤ α.val f :=
    (hf.partial_mem α).coeFn_toLp
  have hz : ⇑(v (zero m)) =ᵐ[volume] f := by
    simpa only [zero,Weighted.derivative_zero] using he (zero m)
  have hv : v ∈ H m E := by
    rw [H.mem_iff]
    intro α
    exact (hf.1.weak α).congr (ae_restrict_of_ae hz.symm) (ae_restrict_of_ae (he α).symm)
  exact ⟨⟨v,hv⟩,hz⟩

theorem partial_ae {u : Space m E} (he : ⇑(H.value m u) =ᵐ[volume] f) (α : JetIndex m) :
    derivative ⊤ α.val f =ᵐ[volume] H.read α u := by
  letI := FiniteDimensional.complete ℝ E
  have h := (H.weak_partial u α).congr (ae_restrict_of_ae he) EventuallyEq.rfl
  simpa only [Weighted.vol_top] using Weighted.derivative_unique h

theorem class_norm {u : Space m E} (he : ⇑(H.value m u) =ᵐ[volume] f) :
    unweighted m f = ‖u‖ₑ := by
  rw [← ofReal_norm,H.norm_eq,ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ofReal_norm,Lp.enorm_def]
  exact eLpNorm_congr_ae (partial_ae he α)

theorem mem_iff_class :
    Mem m f ↔ ∃ u : Space m E, ⇑(H.value m u) =ᵐ[volume] f := by
  refine ⟨Mem.exists_class,?_⟩
  rintro ⟨u,he⟩
  exact ⟨fun α => ⟨_,(H.weak_partial u α).congr (ae_restrict_of_ae he) EventuallyEq.rfl⟩,
    (class_norm he).trans_lt enorm_lt_top⟩

end Curvature.Elliptic.ReferenceChart
