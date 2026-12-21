import Curvature.Terminal.InitialJets.Contractions
import Curvature.DivCurl.LeafRecovery

/-!
# Integrating the component majorants

First sum the term costs of one expression. Then sum over every
ordered assignment of spatial and normal indices. This is a fixed
finite sum before the hypersurface or its frame is chosen.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Terminal.InitialJets

open Harmonic (X)
open Tensor.WeightedContractions
open DivCurl.MaximalVacuum (slotNormals freeIndices slotEmbedding_free)
open InitialProducts (prod continuous_prod prod_nonneg)
open Sequence (ControlledCover)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

universe u v
variable (D : MaximalData.{u}) {r S N B : ℝ} {κ : Type v} {p : κ → D.M}
    (h : ControlledCover.{u,0,0,v} D.metric r S N p)
    (hB : 0 ≤ B) (h₀ : D.P 0 ≤ ENNReal.ofReal B)
    {m s w : ℕ} (hm : 1 ≤ m) (hf : D.P m < ⊤)

local notation "μ" => D.metric.spatialVolume b₀

include h hB h₀ hm hf in
theorem majorant_two (E : Expression s w) (hw : w ∈ Icc 2 (m+2)) :
    eLpNorm (majorant D E) 2 μ ≤ ENNReal.ofReal (cost E) *
      (ENNReal.ofReal (InitialProducts.constant m r S N B) * D.P m) := by
  induction E with
  | nil => rw [show majorant D ([] : Expression s w) = 0 from rfl, eLpNorm_zero]; exact zero_le
  | cons t E ih =>
    let f := fun x => factorCost t * prod D t.factors x
    have hc := factorCost_nonneg t
    have hh : eLpNorm f 2 μ ≤ ENNReal.ofReal (factorCost t) *
        (ENNReal.ofReal (InitialProducts.constant m r S N B) * D.P m) := by
      have hw' : InitialProducts.weight t.factors ∈ Icc 2 (m+2) := by
        rw [InitialProducts.weight,t.weight_eq]
        exact hw
      refine le_trans ?_ (mul_le_mul_right (InitialProducts.products D h hB h₀ hm hf _ hw') _)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
      dsimp only [f]
      rw [norm_mul,Real.norm_of_nonneg hc]
    have h₁ := D.metric.spatialVolume_measurable b₀
      (continuous_const.mul (continuous_prod D t.factors) : Continuous f).measurable
    have h₂ := D.metric.spatialVolume_measurable b₀ (continuous_majorant D E).measurable
    change eLpNorm (f + majorant D E) 2 μ ≤ ENNReal.ofReal (factorCost t + cost E) * _
    rw [ENNReal.ofReal_add hc (cost_nonneg E),add_mul]
    exact (eLpNorm_add_le h₁.aestronglyMeasurable h₂.aestronglyMeasurable (by norm_num)).trans
      (add_le_add hh ih)

abbrev Ordered (q : ℕ) := Fin (4+q) → Slot
abbrev Expressions (q : ℕ) :=
  ∀ τ : Finset (Fin (4+q)), Expression (4+q-τ.card) (q+2)

variable {q : ℕ} (E : Expressions q)

def orderCost := ∑ i : Ordered q, cost (E (slotNormals i))
def orderBound (x : D.M) := ∑ i : Ordered q, majorant D (E (slotNormals i)) x

theorem orderCost_nonneg : 0 ≤ orderCost E :=
  Finset.sum_nonneg fun _ _ => cost_nonneg _

theorem orderBound_nonneg (x : D.M) : 0 ≤ orderBound D E x :=
  Finset.sum_nonneg fun _ _ => majorant_nonneg D _ _

include h hB h₀ hm hf in
theorem orderBound_two (hq : q ≤ m) :
    eLpNorm (orderBound D E) 2 μ ≤ ENNReal.ofReal (orderCost E) *
      (ENNReal.ofReal (InitialProducts.constant m r S N B) * D.P m) := by
  rw [orderCost,ENNReal.ofReal_sum_of_nonneg (fun _ _ => cost_nonneg _),Finset.sum_mul]
  have hw : q+2 ∈ Icc 2 (m+2) := ⟨by omega,by omega⟩
  refine (Sequence.extended_triangle μ (by norm_num : (1:ℝ≥0∞) ≤ 2) Finset.univ
    (fun i : Ordered q => majorant D (E (slotNormals i))) (fun _ _ =>
      D.metric.spatialVolume_measurable b₀ (continuous_majorant D _).measurable)).trans ?_
  exact Finset.sum_le_sum fun _ _ => majorant_two D h hB h₀ hm hf _ hw

end Curvature.Terminal.InitialJets
