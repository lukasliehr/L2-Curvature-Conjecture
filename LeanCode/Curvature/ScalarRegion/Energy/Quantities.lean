import Curvature.ScalarRegion.Energy.Square
import Curvature.ScalarRegion.Energy.Current.Flux
import Curvature.ScalarRegion.Energy.Current.Regularity

/-!
# Quantities on a cut of a maximal frame

Lemma 124.7 (`st:fm187-1:cut-energy`). The index for the full optical
faces is arbitrary. Each phase has its own neighbourhood and level.
The curl contraction for each fixed j is summed in i before taking
the square.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel Energy

namespace Field

variable {R : CutData} {K : Type*} [Fintype K] (Z : Field R K)

def V := R.supSize Z.valueSq

theorem square_values : R.Square Z.valueSq := by
  refine ⟨continuousOn_finsetSum _ (fun m _ => ?_), fun p _ => Z.value_nonneg p⟩
  have hc : ContinuousOn (Z.z m) (R.Ω ∪ R.Γ) :=
    Germ.continuous R.union_subset (Z.smooth m)
  exact (hc.mono subset_union_left).pow 2

end Field

namespace Frame

variable {R : CutData} (F : Frame R) {K : Type*} [Fintype K] (Z : Field R K)
    {p : ChartPoint}

def partialSq (p : ChartPoint) :=
  ∑ m, (Z.d m p (R.T p)^2 + ∑ i : Spatial, Z.d m p (F.e p i.succ)^2)

def faceSq (o : Optical R R.last) (p : ChartPoint) :=
  ∑ m, (Z.d m p (o.phase.L p)^2 +
    ∑ i : Spatial, projection (F.entry p (o.phase.L p))
      (fun j => Z.d m p (F.e p j.succ)) i ^ 2)

def accSq (p : ChartPoint) := ∑ i, F.a p i ^ 2

def sourceSq (p : ChartPoint) := ∑ m, F.source (Z.z m) p ^ 2

def contractionSq (j : Spatial) (p : ChartPoint) :=
  ∑ m, (∑ i : Spatial, F.k p i j * Z.d m p (F.e p i.succ)) ^ 2

def E := R.supSize (F.partialSq Z)

def opticalSize (o : Optical R R.last) :=
  rootSize (o.measure.restrict (R.Ω ∩ o.level)) (F.faceSq Z o)

def flux {ι : Type*} (H : ι → Optical R R.last) := ⨆ i, F.opticalSize Z (H i)

def G₁ := R.L1L2 (F.sourceSq Z)

def Aacc := eLpNorm (fun p => Real.sqrt (F.accSq p)) ⊤ R.bulkMeasure

def Kj (j : Spatial) := rootSize R.bulkMeasure (F.contractionSq Z j)

theorem flux_empty {ι : Type*} [IsEmpty ι] (H : ι → Optical R R.last) : F.flux Z H = 0 := by
  simp [flux]

theorem square_partial : R.Square (F.partialSq Z) := by
  have hc := (Z.good .energy).continuous.mono (show R.Ω ⊆ R.Ω ∪ R.Γ from subset_union_left)
  have ht := R.smoothT.smoothOn.continuousOn.mono (show R.Ω ⊆ R.O from fun _ hp => hp.1)
  exact ⟨(continuousOn_const.mul (hc.clm_apply ht)).congr (fun p hp => (F.top_energy Z hp.1).symm),
    fun _ _ => by unfold partialSq; positivity⟩

theorem square_source : R.Square (F.sourceSq Z) :=
  ⟨continuousOn_finsetSum _ (fun m _ => (F.continuous_source Z m).pow 2),
    fun _ _ => by unfold sourceSq; positivity⟩

theorem square_acc : R.Square F.accSq :=
  ⟨continuousOn_finsetSum _ (fun i _ => (F.continuous_a i).pow 2),
    fun _ _ => by unfold accSq; positivity⟩

theorem square_contraction (j : Spatial) : R.Square (F.contractionSq Z j) := by
  have hc (m) : ContinuousOn (Z.d m) R.Ω :=
    Germ.continuous (fun _ hp => hp.1) fun _ hp => Z.derivative m (Or.inl hp)
  have he (i) : ContinuousOn (fun p => F.e p i) R.Ω :=
    (F.smooth i).smoothOn.continuousOn.mono fun _ h => h.1
  refine ⟨continuousOn_finsetSum _ (fun m _ => ?_),fun _ _ => by unfold contractionSq; positivity⟩
  exact (continuousOn_finsetSum _ (fun i _ =>
    (F.continuous_k i j).mul ((hc m).clm_apply (he i.succ)))).pow 2

theorem finite_acc : F.Aacc < ⊤ ∧
    ∀ᵐ p ∂R.bulkMeasure, Real.sqrt (F.accSq p) ≤ F.Aacc.toReal := by
  obtain ⟨B,hB⟩ := R.compact.exists_bound_of_continuousOn F.square_acc.cont.sqrt
  have hf : F.Aacc < ⊤ := by
    rw [Aacc,eLpNorm_exponent_top]
    exact eLpNormEssSup_lt_top_of_ae_bound (R.ae_bulk.mono hB)
  refine ⟨hf,?_⟩
  have he : ∀ᵐ p ∂R.bulkMeasure, ‖Real.sqrt (F.accSq p)‖ₑ ≤ F.Aacc := by
    rw [Aacc,eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  filter_upwards [he] with p hp
  rw [← ofReal_norm,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hp
  exact (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp hp

theorem slice_formula (s : ℝ) :
    R.sliceIntegral (F.partialSq Z) s =
      2 * ∫ x, Z.P .energy (s,x) (R.T (s,x)) ∂R.sliceMeasure s := by
  rw [CutData.sliceIntegral,← integral_const_mul]
  exact integral_congr_ae ((R.ae_slice s).mono fun _ hp => (F.top_energy Z hp.1).symm)

end Frame
end Curvature.ScalarRegion
