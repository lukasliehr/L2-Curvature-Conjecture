import Curvature.Optical.Planar.LeafSlices.Coordinates
import Curvature.Sharp.Setting

/-!
# Weak spatial derivatives of coordinate lists

For `st:fm095-1:leaf-slices` the weak identity `W = ∇F` on the slab is read
as an identity between coordinate lists, with a matrix that is continuous up
to the caps by (P1). A measurable field is square integrable in fibre norm
exactly when its coordinate list is square integrable.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.LeafSlices

open Sharp (X slab time openSlab)
open Sharp.Frame
open Heat.Plane (Comparable)
open Sobolev (axis HasWeakDeriv)

variable {K T : ℝ} {p q : ℕ}

/-- A measurable field with finite L² norm of its fibre length. -/
def Square (T : ℝ) (P : ℝ → Comparable K) (F : SlabField p q) : Prop :=
  (∀ I J, AEStronglyMeasurable (fun z => Tensor.components basis p q (F z) (I,J)) (slab T)) ∧
    eLpNorm (fun z : Base => Tensor.metricNorm ((P z.1).riemannian.flat z.2) (F z)) 2
      (slab T) < ⊤

theorem lists_measurable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Tensor X p q} :
    AEStronglyMeasurable (fun z => components basis p q (F z)) μ ↔
      ∀ I J, AEStronglyMeasurable (fun z => Tensor.components basis p q (F z) (I,J)) μ := by
  constructor
  · intro h I J
    have he := (PiLp.continuous_apply 2 (fun _ : Word (p+q) => ℝ)
      (Fin.append I J)).comp_aestronglyMeasurable h
    exact he.congr (.of_forall fun z => components_append basis p q (F z) I J)
  · intro h
    refine (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun w => ?_).aestronglyMeasurable
    exact (h _ _).aemeasurable

/-- The fibre norm may be replaced by the norm of the coordinate list. -/
theorem square_iff {P : ℝ → Comparable K} {F : SlabField p q} :
    Square T P F ↔ MemLp (fun z => components basis p q (F z)) 2 (slab T) := by
  have hb (z : Base) := fibre_bounds (P z.1) z.2 (F z)
  have hn (z : Base) : 0 ≤ Tensor.metricNorm ((P z.1).riemannian.flat z.2) (F z) :=
    Real.sqrt_nonneg _
  constructor
  · intro h
    refine ⟨lists_measurable.mpr h.1,?_⟩
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := listCost K (p+q))
      (.of_forall fun z => ?_) 2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)
    rw [Real.norm_of_nonneg (hn z)]
    exact (hb z).2
  · intro h
    refine ⟨lists_measurable.mp h.1,?_⟩
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := listCost K (p+q))
      (.of_forall fun z => ?_) 2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)
    rw [Real.norm_of_nonneg (hn z)]
    exact (hb z).1

/-- The new slot of a gradient type in direction `i`, on coordinate lists. -/
def rowMap (p q : ℕ) (i : Fin 2) : ListSpace (p+(q+1)) →L[ℝ] ListSpace (p+q) :=
  LinearMap.toContinuousLinearMap ((components basis p q).toLinearMap ∘ₗ
    Tensor.insert 0 (axis i) ∘ₗ (components basis p (q+1)).symm.toLinearMap)

theorem rowMap_apply (U : Tensor X p (q+1)) (i : Fin 2) :
    rowMap p q i (components basis p (q+1) U) =
      components basis p q (Tensor.insert 0 (axis i) U) := by
  change components basis p q (Tensor.insert 0 (axis i) ((components basis p (q+1)).symm
    (components basis p (q+1) U))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem rows_square {P : ℝ → Comparable K} {W : SlabField p (q+1)} (hW : Square T P W)
    (i : Fin 2) :
    MemLp (fun z => components basis p q (Tensor.insert 0 (axis i) (W z))) 2 (slab T) := by
  refine ((rowMap p q i).comp_memLp' (square_iff.mp hW)).ae_eq (.of_forall fun z => ?_)
  exact rowMap_apply (W z) i

/-- Assembly of the entries of a spatial weak derivative. -/
theorem weak_list {r : ℕ} {u v : Base → ListSpace r} {d : Base}
    (hw : ∀ i, HasWeakDeriv volume (openSlab T) [d] (fun z => u z i) (fun z => v z i)) :
    HasWeakDeriv volume (openSlab T) [d] u v := by
  let b := EuclideanSpace.basisFun (Word r) ℝ
  let E (i : Word r) := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  have he := HasWeakDeriv.finset_sum Finset.univ (fun i _ => (hw i).postcomp (E i))
  exact he.congr (Eventually.of_forall fun z => b.sum_repr (u z))
    (Eventually.of_forall fun z => b.sum_repr (v z))

theorem space_lists {P : ℝ → Comparable K} {F : SlabField p q} {W : SlabField p (q+1)}
    (h : WeakSpace T P F W) (i : Fin 2) :
    HasWeakDeriv volume (openSlab T) [(0,axis i)] (fun z => components basis p q (F z))
      (fun z => components basis p q (Tensor.insert 0 (axis i) (W z)) -
        slotMatrix (P z.1) p q z.2 i (components basis p q (F z))) := by
  apply weak_list
  intro w
  obtain ⟨⟨I,J⟩,rfl⟩ := (words p q).surjective w
  have hd := h i I J
  rw [basis_axis] at hd
  refine hd.congr (.of_forall fun z => (components_append basis p q (F z) I J).symm)
    (.of_forall fun z => ?_)
  dsimp only
  rw [slotMatrix_apply,← map_sub,← basis_axis]
  exact (components_append basis p q _ I J).symm

section Coefficients

private def lower : (X →L[ℝ] Chart.Form X) →L[ℝ] (X →L[ℝ] Chart.Form X) :=
  LinearMap.toContinuousLinearMap {
    toFun := Chart.koszul
    map_add' u v := by
      ext a b c
      simp only [Chart.koszul_apply,add_apply]
      ring
    map_smul' t v := by
      ext a b c
      simp only [Chart.koszul_apply,smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }

variable {P : ℝ → Comparable K} (hT : 0 < T)
    (hP : ContDiffOn ℝ ∞ (fun z : Base => (P z.1).g z.2) (strip T))

include hT hP in
/-- The connection of the metric path is smooth up to the caps, by (P1) alone. -/
theorem path_christoffel :
    ContDiffOn ℝ ∞ (fun z : Base => Chart.christoffel (P z.1).g z.2) (strip T) := by
  have hd := Slab.spatial (f := fun t => (P t).g) hT hP
  have hi : ContDiffOn ℝ ∞ (fun z : Base => ((P z.1).g z.2).inverse) (strip T) :=
    fun z hz => by
      have he : ContDiffAt ℝ ∞ (fun B : Chart.Form X => B.inverse) ((P z.1).g z.2) :=
        ((P z.1).chart.invertible z.2 (mem_univ _)).contDiffAt_map_inverse
      exact he.comp_contDiffWithinAt z (hP z hz)
  exact ((ContinuousLinearMap.compL ℝ X (X →L[ℝ] ℝ) X).contDiff.comp_contDiffOn hi).clm_comp
    (lower.contDiff.comp_contDiffOn hd)

include hT hP in
theorem path_matrix (p q : ℕ) (i : Fin 2) :
    ContinuousOn (fun z : Base => slotMatrix (P z.1) p q z.2 i) (strip T) := by
  refine slotMatrix_continuous (P := fun z : Base => P z.1) (y := fun z : Base => z.2)
    fun a b => ?_
  simp only [Spatial.gamma,Tensor.frameMatrix_apply]
  exact ((basis.dualBasis a).toContinuousLinearMap.contDiff.comp_contDiffOn
    (((path_christoffel hT hP).clm_apply (contDiffOn_const (c := basis i))).clm_apply
      (contDiffOn_const (c := basis b)))).continuousOn

end Coefficients

end Curvature.Optical.Planar.LeafSlices
