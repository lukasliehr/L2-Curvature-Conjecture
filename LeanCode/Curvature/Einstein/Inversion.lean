import Curvature.Einstein.Extrema

/-!
# Smooth coefficient functions on the admissible locus

Definition 27.6. Positive definiteness of the inverse spatial
block is an open condition in the space of symmetric matrices.

See `st:einstein-a:setting`.
-/

open Filter Module Set Matrix
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

theorem isOpen_regular : IsOpen regular := by
  have he : regular = (fun z : Sym 4 => z.val) ⁻¹' {A | A.det ≠ 0} := by
    ext z
    exact z.val.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero
  rw [he]
  exact (matrix_inverse_smooth (Fin 4)).1.preimage continuous_subtype_val

theorem admissible_regular : admissible ⊆ regular := fun _ hz => hz.1

theorem isOpen_admissible : IsOpen admissible := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hu : regular ∈ 𝓝 z := isOpen_regular.mem_nhds hz.1
  let f := fun y : Sym 4 => (⟨spatial y.val⁻¹,(symm y).inv.submatrix Fin.succ⟩ :
    {A : Mat 3 // A.IsSymm})
  have hc : ContinuousAt f z := by
    apply tendsto_subtype_rng.mpr
    exact spatial_inverse_continuous.continuousAt hu
  have hp := (Symmetric.isOpen_posDef (Fin 3)).mem_nhds (x := f z) hz.2.2
  have ht : ContinuousAt (fun y : Sym 4 => y.val⁻¹ 0 0) z :=
    (continuous_id.matrix_elem 0 0).continuousAt.comp
      (inverse_smooth.continuousOn.continuousAt hu)
  filter_upwards [hu,ht.eventually (gt_mem_nhds hz.2.1),hc.preimage_mem_nhds hp] with y hy hy' hy''
  exact ⟨hy,hy',hy''⟩

def entry (n : ℕ) (i j : Fin n) : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun A := A i j
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def spatialL : Mat 4 →L[ℝ] Mat 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := spatial
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem inverse_entry_smooth (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : Sym 4 => z.val⁻¹ i j) regular :=
  (entry 4 i j).contDiff.comp_contDiffOn inverse_smooth

theorem spatial_inverse_smooth :
    ContDiffOn ℝ ∞ (fun z : Sym 4 => (spatial z.val⁻¹)⁻¹) admissible := by
  refine (matrix_inverse_smooth (Fin 3)).2.1.comp
    (spatialL.contDiff.comp_contDiffOn (inverse_smooth.mono admissible_regular)) ?_
  exact fun _ hz => hz.2.2.det_pos.ne'

theorem spatial_inverse_entry_smooth (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : Sym 4 => (spatial z.val⁻¹)⁻¹ i j) admissible :=
  (entry 3 i j).contDiff.comp_contDiffOn spatial_inverse_smooth

theorem time_reciprocal_smooth :
    ContDiffOn ℝ ∞ (fun z : Sym 4 => (z.val⁻¹ 0 0)⁻¹) admissible :=
  ((inverse_entry_smooth 0 0).mono admissible_regular).inv fun _ hz => hz.2.1.ne

end Curvature.Einstein
