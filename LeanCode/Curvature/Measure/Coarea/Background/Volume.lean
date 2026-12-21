import Curvature.Measure.ProductVolume
import Curvature.Measure.Coarea.Integrals

/-!
# Euclidean volume in split coordinates

Lemma 30.2 (`st:xb-032:coordinate-volume`) and the coordinate boxes
of Remark 30.1. Either block of the split can be empty, and a box in
zero dimensions has volume one.
-/

open Filter MeasureTheory Metric Set Finset
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Coarea

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Split a vector into its two blocks, with the usual product topology. -/
def coordinateSplit (ι κ : Type*) [Fintype ι] [Fintype κ] :
    EuclideanSpace ℝ (ι ⊕ κ) ≃L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : ι ⊕ κ => ℝ)).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

theorem coordinateSplit_apply (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    (∀ i, (coordinateSplit ι κ x).1 i = x (Sum.inl i)) ∧
    ∀ j, (coordinateSplit ι κ x).2 j = x (Sum.inr j) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem coordinate_volume (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (coordinateSplit ι κ) volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp _ _).comp
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : ι ⊕ κ => ℝ)).measurePreserving

theorem coordinate_volume_restrict {S : Set (EuclideanSpace ℝ ι)} {T : Set (EuclideanSpace ℝ κ)}
    (hs : MeasurableSet S) (ht : MeasurableSet T) :
    MeasurePreserving (coordinateSplit ι κ)
      (volume.restrict (coordinateSplit ι κ ⁻¹' (S ×ˢ T)))
      ((volume.restrict S).prod (volume.restrict T)) := by
  rw [Measure.prod_restrict]
  exact (coordinate_volume ι κ).restrict_preimage (hs.prod ht)

theorem empty_coordinates (ι : Type*) [Fintype ι] [IsEmpty ι] :
    (volume : Measure (EuclideanSpace ℝ ι)) = Measure.dirac 0 :=
  volume_euclideanSpace_eq_dirac ι

theorem coordinate_singleton [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    volume ({x} : Set (EuclideanSpace ℝ ι)) = 0 := by
  have he : {x} = {y : EuclideanSpace ℝ ι | ∀ i, x i ≤ y i ∧ y i ≤ x i} := by
    ext y
    exact ⟨fun h => by rw [mem_singleton_iff.mp h]; exact fun _ => ⟨le_rfl,le_rfl⟩,
      fun h => mem_singleton_iff.mpr (PiLp.ext fun i => le_antisymm (h i).2 (h i).1)⟩
  rw [he,box_volume]
  simp

theorem bounded_volume {S : Set (EuclideanSpace ℝ ι)} (h : Bornology.IsBounded S) :
    volume S < ⊤ := h.measure_lt_top

/-- Open boxes, with the same side-length normalization as closed boxes. -/
theorem open_box_volume (a b : ι → ℝ) :
    volume {x : EuclideanSpace ℝ ι | ∀ i, a i < x i ∧ x i < b i} =
      ∏ i, ENNReal.ofReal (b i - a i) := by
  have he : {x : EuclideanSpace ℝ ι | ∀ i, a i < x i ∧ x i < b i} =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Set.Ioo (a i) (b i)) := by
    ext x
    simp [Set.mem_pi,Set.Ioo]
  rw [he,(PiLp.volume_preserving_ofLp ι).measure_preimage
    (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).measurableSet.nullMeasurableSet,
    Real.volume_pi_Ioo]

/-- A positive-volume coordinate box about any prescribed point of an
open set. This statement includes the empty index type. -/
theorem open_contains_box {U : Set (EuclideanSpace ℝ ι)} (ho : IsOpen U)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ U) :
    ∃ a b : ι → ℝ, let S := {y : EuclideanSpace ℝ ι | ∀ i, a i < y i ∧ y i < b i}
      x ∈ S ∧ IsOpen S ∧ S ⊆ U ∧ 0 < volume S := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho x hx
  let d := ε / (Fintype.card ι + 1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let a := fun i => x i - d
  let b := fun i => x i + d
  refine ⟨a,b,fun i => ⟨sub_lt_self _ hd,lt_add_of_pos_right _ hd⟩,?_,?_,?_⟩
  · have hs : {y : EuclideanSpace ℝ ι | ∀ i, a i < y i ∧ y i < b i} =
        ⋂ i, (fun y : EuclideanSpace ℝ ι => y i) ⁻¹' Set.Ioo (a i) (b i) := by
      ext y
      simp [Set.Ioo]
    rw [hs]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply _ _ i)
  · intro y hy
    apply he
    rw [mem_ball,dist_eq_norm]
    have hb (i : ι) : ‖(y-x) i‖ ≤ d := by
      obtain ⟨hi,hj⟩ := hy i
      unfold a at hi
      unfold b at hj
      rw [PiLp.sub_apply,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hh : ‖y-x‖ ≤ ∑ i, ‖(y-x) i‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [PiLp.norm_sq_eq_of_L2]
      exact sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    apply (hh.trans (sum_le_sum fun i _ => hb i)).trans_lt
    rw [sum_const,card_univ,nsmul_eq_mul]
    have hd' : (Fintype.card ι + 1 : ℝ) * d = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  · rw [open_box_volume]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (ENNReal.ofReal_pos.mpr (by unfold a b; linarith)).ne')

end Curvature.Coarea
