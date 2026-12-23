import Curvature.Connection.Temporal.Improvement.Evaluations
import Curvature.Connection.Temporal.Improvement.Inputs

/-!
# The scalar inverse on the leaves and its integration in time

Steps 4 and 5 of `st:a20-temporal-connection:improvement`. For almost every time all slice norms of
the twelve entries `w` of `(Tq,b)`, of `dw` and of the inputs are finite. Then `w(t)` is the
normalized solution of the leaf equation and it is bounded by the inputs. The bounds are integrated
in time and summed over the entries, which gives the size `L` of the array `(Tq,b)`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Connection.Temporal.Improvement

open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_reindex)
open Green (Covector)
open Harmonic (X volumeMeasure)
open LeafInverse (inverseCost)
open Optical.Lapse
open Optical.Lapse.Framed (len len_nonneg slice_smooth)
open ProductSlab (TimeNorms.const_mul TimeNorms.mono TimeNorms.sum_le)

local notation "S" => 𝓘(ℝ,X)

variable {s t : ℝ}

/-! ### Arrays -/

/-- The order of the rotational pair is reversed between `(Tq,b)` and the indexed entries. -/
def reversePair : SourceIndex ≃ SourceIndex :=
  (Equiv.prodComm (Fin 3) (Fin 3)).sumCongr (Equiv.refl (Fin 3))

section Arrays

variable (B : Framed s)

theorem rotationRate_reverse : ∀ i : SourceIndex, B.rotationRate i = B.entryW (reversePair i)
  | .inl _ => rfl
  | .inr _ => rfl

theorem rotationRate_len (y : ChartPoint) : len B.rotationRate y = len B.entryW y := by
  refine (congrArg arrayNorm (funext fun i => ?_)).trans
    (arrayNorm_reindex reversePair fun i => B.entryW i y)
  exact congrFun (rotationRate_reverse B i) y

theorem d_rotationRate_len (y : ChartPoint) : len (B.d B.rotationRate) y =
    arrayNorm fun i : SourceIndex => len (B.ds (B.entryW i)) y := by
  have h₁ : len (B.d B.rotationRate) y =
      arrayNorm fun p : SourceIndex × Fin 3 => B.ds (B.entryW p.1) p.2 y := by
    refine Eq.trans (congrArg arrayNorm (funext fun p : Fin 3 × SourceIndex => ?_))
      (arrayNorm_reindex ((Equiv.prodComm (Fin 3) SourceIndex).trans
        (reversePair.prodCongr (Equiv.refl (Fin 3)))) fun p : SourceIndex × Fin 3 =>
          B.ds (B.entryW p.1) p.2 y)
    change B.ds (B.rotationRate p.2) p.1 y = B.ds (B.entryW (reversePair p.2)) p.1 y
    rw [rotationRate_reverse]
  exact h₁.trans (ProductSlab.ProductSource.arrayNorm_prod _)

/-- An entry and its frame derivatives are parts of the arrays `(Tq,b)` and `d(Tq,b)`. -/
theorem entry_le_rate (i : SourceIndex) (y : ChartPoint) :
    len (fun _ : Unit => B.entryW i) y ≤ len B.rotationRate y ∧
      len (B.ds (B.entryW i)) y ≤ len (B.d B.rotationRate) y := by
  constructor
  · rw [Fields.len_unit,rotationRate_len]
    exact Fields.entry_le_len B.entryW i y
  · rw [d_rotationRate_len]
    exact (le_abs_self _).trans (Strategy.entry_le_norm
      (fun i : SourceIndex => len (B.ds (B.entryW i)) y) i)

/-- The length of an array is at most the sum of the lengths of its entries. -/
theorem rate_le_entries (y : ChartPoint) :
    len B.rotationRate y ≤ ∑ i : SourceIndex, len (fun _ : Unit => B.entryW i) y ∧
      len (B.d B.rotationRate) y ≤ ∑ i : SourceIndex, len (B.ds (B.entryW i)) y := by
  constructor
  · rw [rotationRate_len]
    refine (Strategy.norm_le_sum fun i => B.entryW i y).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => (Fields.len_unit (B.entryW i) y).symm
  · rw [d_rotationRate_len]
    refine (Strategy.norm_le_sum _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (len_nonneg _ _)

end Arrays

/-! ### Finite slice norms -/

/-- The slice norms of an array with a finite norm in `L²(dt)` are finite for almost every time. -/
theorem slice_finite {B : Fields s} (hB : B.MetricFamily) {ι : Type*} [Fintype ι]
    {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContinuousOn (U i) (slab s)) {z : ℝ≥0∞}
    (h : B.mixed 2 z U < ⊤) : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 s),
      B.leafSize t z U < ⊤ := by
  have hm := hB.leafSize_aemeasurable (.of_continuous hU) z
  rw [Fields.mixed_leafSize,eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top] at h
  simp only [enorm_eq_self] at h
  refine (ae_lt_top' (hm.pow_const _) h.ne).mono fun t ht => ?_
  by_contra hn
  rw [not_lt_top_iff.mp hn,ENNReal.top_rpow_of_pos (by norm_num)] at ht
  exact lt_irrefl _ ht

/-- The finite slice norms at one time for one entry. -/
structure FiniteSlice (D : Framed s) (t : ℝ) (i : SourceIndex) : Prop where
  source : D.leafSize t rE (fun _ : Unit => D.source i) < ⊤
  flux : ∀ l, D.leafSize t sE (fun _ : Unit => D.flux i l) < ⊤
  value : D.leafSize t pE (fun _ : Unit => D.entryW i) < ⊤
  gradient : D.leafSize t sE (D.ds (D.entryW i)) < ⊤

/-- The common set of times for the twelve entries has full measure. -/
theorem finite_slices (D : Framed s) (h : D.rotationSize < ⊤)
    (h₁ : ∀ i, D.mixed 2 rE (fun _ : Unit => D.source i) < ⊤)
    (h₂ : ∀ i l, D.mixed 2 sE (fun _ : Unit => D.flux i l) < ⊤) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 s), ∀ i, FiniteSlice D t i := by
  have hB := D.metricFamily
  have a₁ := ae_all_iff.mpr fun i => slice_finite hB
    (fun _ : Unit => (D.source_smoothOn i).continuousOn) (h₁ i)
  have a₂ := ae_all_iff.mpr fun i => ae_all_iff.mpr fun l => slice_finite hB
    (fun _ : Unit => (D.flux_smoothOn i l).continuousOn) (h₂ i l)
  have a₃ := slice_finite hB (fun i => (D.rotationRate_smooth i).continuousOn)
    (le_self_add.trans_lt h)
  have a₄ := slice_finite hB (fun i => (D.d_smooth D.rotationRate_smooth i).continuousOn)
    (le_add_self.trans_lt h)
  filter_upwards [a₁,a₂,a₃,a₄,ae_restrict_mem measurableSet_Icc] with t b₁ b₂ b₃ b₄ ht i
  exact ⟨b₁ i,b₂ i,(Fields.leafSize_mono ht fun y _ => (entry_le_rate D i y).1).trans_lt b₃,
    (Fields.leafSize_mono ht fun y _ => (entry_le_rate D i y).2).trans_lt b₄⟩

/-! ### One leaf -/

section Leaf

variable (D : LocalProduct s) (ht : t ∈ Icc 0 s) (i : SourceIndex)

/-- The scalar input `G(t)` and the frame input `(G_l(t))` of the leaf equation. -/
def frameInput (t : ℝ) (x : X) : X := WithLp.toLp 2 fun l => D.flux i l (t,x)

/-- The inputs on a leaf with finite slice norms. -/
theorem inputs_memLp (h : FiniteSlice D.toFramed t i) :
    MemLp (fun x => D.source i (t,x)) rE (volumeMeasure (D.leaf_riemannian ht)) ∧
      MemLp (frameInput D i t) sE (volumeMeasure (D.leaf_riemannian ht)) ∧
      eLpNorm (frameInput D i t) sE (volumeMeasure (D.leaf_riemannian ht)) ≤
        ∑ l, D.leafSize t sE (fun _ : Unit => D.flux i l) := by
  have hc (l : Fin 3) : Continuous fun x : X => D.flux i l (t,x) :=
    (slice_smooth (D.flux_smoothOn i l) ht).continuous
  have hs := h.source
  rw [Fields.leafSize_unit,D.leaf_volume ht] at hs
  have hb : eLpNorm (frameInput D i t) sE (volumeMeasure (D.leaf_riemannian ht)) ≤
      ∑ l, D.leafSize t sE (fun _ : Unit => D.flux i l) := by
    refine (flux_input_le (hg := D.leaf_riemannian ht) hc one_le_sE).trans_eq ?_
    exact Finset.sum_congr rfl fun l _ => by rw [Fields.leafSize_unit,D.leaf_volume ht]
  refine ⟨⟨(slice_smooth (D.source_smoothOn i) ht).continuous.aestronglyMeasurable,hs⟩,⟨?_,?_⟩,hb⟩
  · exact ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp
      (continuous_pi hc)).aestronglyMeasurable
  · exact hb.trans_lt (ENNReal.sum_lt_top.mpr fun l _ => h.flux l)

/-- With finite slice norms `w(t)` is the normalized solution of its leaf equation. -/
theorem entry_normalized (h : FiniteSlice D.toFramed t i) :
    NormalizedSolution (D.leafBasis ht) (D.leaf_riemannian ht) (fun x => D.source i (t,x))
      (frameInput D i t) (fun x => D.entryW i (t,x)) (mvfderiv S fun x => D.entryW i (t,x)) := by
  have hv := h.value
  have hd := h.gradient
  rw [Fields.leafSize_unit,D.leaf_volume ht] at hv
  rw [Fields.leafSize,D.leaf_volume ht] at hd
  have hw := slice_smooth (D.entryW_smooth i) ht
  have he : (D.leaf_riemannian ht).differentialNorm (fun x => D.entryW i (t,x)) =
      fun x => len (D.ds (D.entryW i)) (t,x) :=
    funext fun x => D.differential_len (D.entryW_smooth i) ht x
  refine classical_normalized (contMDiff_iff_contDiff.mpr hw)
    (contMDiff_iff_contDiff.mpr (slice_smooth (D.source_smoothOn i) ht))
    (fun l => contMDiff_iff_contDiff.mpr (slice_smooth (D.flux_smoothOn i l) ht))
    (Framed.entry_leaf_laplacian D.maximal D.vacuum D.coulomb i ht)
    ⟨hw.continuous.aestronglyMeasurable,hv⟩ ?_
  rw [he]
  exact ⟨(Framed.len_continuous (fun l => D.ds_smooth (D.entryW_smooth i) l)
    ht).aestronglyMeasurable,hd⟩

/-- The estimate on a leaf. -/
theorem entry_leaf_bounds {γ : ℝ}
    (H : InverseHypotheses cartesian (D.leafBasis ht) (D.leaf_riemannian ht) γ)
    (h : FiniteSlice D.toFramed t i) :
    D.leafSize t sE (D.ds (D.entryW i)) ≤ ENNReal.ofReal (inverseCost 2) *
        (D.leafSize t rE (fun _ : Unit => D.source i) +
          ∑ l, D.leafSize t sE (fun _ : Unit => D.flux i l)) ∧
      D.leafSize t pE (fun _ : Unit => D.entryW i) ≤
        ENNReal.ofReal valueCost * D.leafSize t sE (D.ds (D.entryW i)) := by
  obtain ⟨h₁,h₂,h₃⟩ := inputs_memLp D ht i h
  obtain ⟨b₁,b₂⟩ := normalized_bounds H h₁ h₂ (entry_normalized D ht i h)
  have he : eLpNorm (Green.covectorLength (D.leafMetric t) (mvfderiv S fun x => D.entryW i (t,x)))
      sE (volumeMeasure (D.leaf_riemannian ht)) = D.leafSize t sE (D.ds (D.entryW i)) := by
    rw [LeafHessian.length_differential (D.leaf_riemannian ht),Fields.leafSize,D.leaf_volume ht]
    exact congrArg (fun f => eLpNorm f sE (volumeMeasure (D.leaf_riemannian ht)))
      (funext fun x => D.differential_len (D.entryW_smooth i) ht x)
  rw [he] at b₁ b₂
  rw [Fields.leafSize_unit,Fields.leafSize_unit,D.leaf_volume ht]
  exact ⟨b₁.trans (mul_le_mul_right (add_le_add_right h₃ _) _),b₂⟩

end Leaf

/-! ### Integration -/

/-- The integrated bounds of one entry. -/
theorem entry_time_bounds (D : LocalProduct s)
    (H : ∀ {t : ℝ} (ht : t ∈ Icc 0 s), ∃ γ : ℝ,
      InverseHypotheses cartesian (D.leafBasis ht) (D.leaf_riemannian ht) γ)
    (hf : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 s), ∀ i, FiniteSlice D.toFramed t i)
    (i : SourceIndex) :
    D.mixed 2 sE (D.ds (D.entryW i)) ≤ ENNReal.ofReal (inverseCost 2) *
        (D.mixed 2 rE (fun _ : Unit => D.source i) +
          ∑ l, D.mixed 2 sE (fun _ : Unit => D.flux i l)) ∧
      D.mixed 2 pE (fun _ : Unit => D.entryW i) ≤
        ENNReal.ofReal valueCost * D.mixed 2 sE (D.ds (D.entryW i)) := by
  have hB := D.metricFamily
  have m₀ : AEMeasurable (fun t => D.leafSize t rE (fun _ : Unit => D.source i))
      (volume.restrict (Icc 0 s)) := hB.leafSize_aemeasurable
    (.of_continuous fun _ => (D.source_smoothOn i).continuousOn) rE
  have m₁ (l : Fin 3) : AEMeasurable (fun t => D.leafSize t sE (fun _ : Unit => D.flux i l))
      (volume.restrict (Icc 0 s)) := hB.leafSize_aemeasurable
    (.of_continuous fun _ => (D.flux_smoothOn i l).continuousOn) sE
  have m₂ : AEMeasurable (fun t => D.leafSize t sE (D.ds (D.entryW i)))
      (volume.restrict (Icc 0 s)) := hB.leafSize_aemeasurable
    (.of_continuous fun l => (D.ds_smooth (D.entryW_smooth i) l).continuousOn) sE
  have hb : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 s),
      D.leafSize t sE (D.ds (D.entryW i)) ≤ ENNReal.ofReal (inverseCost 2) *
        (D.leafSize t rE (fun _ : Unit => D.source i) +
          ∑ l, D.leafSize t sE (fun _ : Unit => D.flux i l)) ∧
      D.leafSize t pE (fun _ : Unit => D.entryW i) ≤
        ENNReal.ofReal valueCost * D.leafSize t sE (D.ds (D.entryW i)) := by
    filter_upwards [hf,ae_restrict_mem measurableSet_Icc] with t h ht
    obtain ⟨γ,hγ⟩ := H ht
    exact entry_leaf_bounds D ht i hγ (h i)
  simp only [Fields.mixed_leafSize]
  constructor
  · -- the sum of the inputs is indexed by one scalar and three fluxes
    let F : Option (Fin 3) → ℝ → ℝ≥0∞
      | none => fun t => D.leafSize t rE (fun _ : Unit => D.source i)
      | some l => fun t => D.leafSize t sE (fun _ : Unit => D.flux i l)
    have hF : ∀ j, AEMeasurable (F j) (volume.restrict (Icc 0 s))
      | none => m₀
      | some l => m₁ l
    have hs (t : ℝ) : ∑ j, F j t = D.leafSize t rE (fun _ : Unit => D.source i) +
        ∑ l, D.leafSize t sE (fun _ : Unit => D.flux i l) := Fintype.sum_option _
    have h₁ := TimeNorms.sum_le (H := fun t => ∑ j, F j t) hF one_le_two
      (.of_forall fun _ => le_rfl)
    rw [Fintype.sum_option] at h₁
    have hm : AEMeasurable (fun t => D.leafSize t rE (fun _ : Unit => D.source i) +
        ∑ l, D.leafSize t sE (fun _ : Unit => D.flux i l)) (volume.restrict (Icc 0 s)) :=
      m₀.add (Finset.aemeasurable_fun_sum _ fun l _ => m₁ l)
    refine (TimeNorms.mono (hb.mono fun t h => h.1)).trans
      ((TimeNorms.const_mul hm two_ne_zero _).trans_le ?_)
    refine mul_le_mul_right (le_trans (le_of_eq ?_) h₁) _
    exact congrArg (fun f => eLpNorm f 2 (volume.restrict (Icc 0 s))) (funext fun t => (hs t).symm)
  · refine (TimeNorms.mono (hb.mono fun t h => h.2)).trans_eq ?_
    exact TimeNorms.const_mul m₂ two_ne_zero _

/-- The size `L` of the array `(Tq,b)` is bounded by the inputs of the twelve equations. -/
theorem rotationSize_le (D : LocalProduct s)
    (H : ∀ {t : ℝ} (ht : t ∈ Icc 0 s), ∃ γ : ℝ,
      InverseHypotheses cartesian (D.leafBasis ht) (D.leaf_riemannian ht) γ)
    (hf : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 s), ∀ i, FiniteSlice D.toFramed t i) :
    D.rotationSize ≤ ∑ i : SourceIndex, (1 + ENNReal.ofReal valueCost) *
      (ENNReal.ofReal (inverseCost 2) * (D.mixed 2 rE (fun _ : Unit => D.source i) +
        ∑ l, D.mixed 2 sE (fun _ : Unit => D.flux i l))) := by
  have hB := D.metricFamily
  have h₁ : D.mixed 2 pE D.rotationRate ≤
      ∑ i : SourceIndex, D.mixed 2 pE (fun _ : Unit => D.entryW i) :=
    hB.mixed_sum (Q := fun i (_ : Unit) => D.entryW i)
      (fun i => .of_continuous fun _ => (D.entryW_smooth i).continuousOn)
      (fun y _ => (rate_le_entries D.toFramed y).1) one_le_pE one_le_two
  have h₂ : D.mixed 2 sE (D.d D.rotationRate) ≤
      ∑ i : SourceIndex, D.mixed 2 sE (D.ds (D.entryW i)) :=
    hB.mixed_sum (Q := fun i => D.ds (D.entryW i))
      (fun i => .of_continuous fun l => (D.ds_smooth (D.entryW_smooth i) l).continuousOn)
      (fun y _ => (rate_le_entries D.toFramed y).2) one_le_sE one_le_two
  refine (add_le_add h₁ h₂).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨b₁,b₂⟩ := entry_time_bounds D H hf i
  refine (add_le_add_left b₂ _).trans ?_
  rw [add_comm,← one_add_mul]
  exact mul_le_mul_right b₁ _

end Curvature.Connection.Temporal.Improvement
