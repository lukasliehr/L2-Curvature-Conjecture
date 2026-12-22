import Curvature.Sharp.Completeness
import Curvature.Sharp.SingleBlock
import Curvature.Fourier.ProductL2

/-!
# Continuous path data and joint slab reconstruction

The path norm of a projected output is its essential supremum on
the positive time interval. The input is reconstructed as a joint
slab L² class using the isometry of the product with the Bochner space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class)
open Fourier.ProductL2 (slice)

variable {T : ℝ} (C : Cutoff)

open scoped Classical in
def pathValue (p : Path T) (t : ℝ) : L2Class 2 ℂ :=
  if ht : t ∈ Icc 0 T then p ⟨t,ht⟩ else 0

theorem pathValue_eq (p : Path T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pathValue p t = p ⟨t,ht⟩ := by rw [pathValue,dif_pos ht]

theorem pathValue_continuous (p : Path T) : ContinuousOn (pathValue p) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_restrict]
  exact p.continuous.congr (fun t => (pathValue_eq p t.property).symm)

theorem path_integrable (p : Path T) : Integrable (fun t => l2 ℂ (pathValue p t)) (time T) :=
  (l2 ℂ).integrable_comp ((pathValue_continuous p).integrableOn_compact isCompact_Icc)

def pathData (p : Path T) : D T ℂ := (path_integrable p).toL1 _

theorem pathData_ae (p : Path T) :
    ⇑(pathData p) =ᵐ[time T] fun t => l2 ℂ (pathValue p t) := (path_integrable p).coeFn_toL1

def projectPath (k : ℕ) (p : Path T) : Path T :=
  ⟨fun t => project C k (p t),(project C k).continuous.comp p.continuous⟩

theorem pathData_block (hT : 0 < T) (p : Path T) (k : ℕ) :
    blockSize C ⊤ (pathData p) k = ‖projectPath C k p‖ₑ := by
  have he : (fun t => block C k (pathData p t)) =ᵐ[time T]
      fun t => project C k (pathValue p t) := by
    filter_upwards [pathData_ae p] with t ht
    rw [ht,block_l2]
  rw [blockSize,eLpNorm_congr_ae he,project_sup C hT (pathValue_continuous p),
    ContinuousMap.enorm_eq_iSup_enorm]
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup_le fun t => ?_)
  · rw [pathValue_eq p ht]
    exact le_iSup_of_le (⟨t,ht⟩ : Icc 0 T) le_rfl
  · refine le_iSup₂_of_le t.val t.property ?_
    rw [pathValue_eq p t.property]
    exact le_rfl

theorem pathData_B (hT : 0 < T) (p : Path T) :
    B C (pathData p) = ∑' k, ‖projectPath C k p‖ₑ :=
  (B_eq C _).trans (tsum_congr (pathData_block C hT p))

namespace IntegratedProduct

abbrev TimeL2 (T : ℝ) := Lp (L2Class 2 ℂ) 2 (time T)

def joint (T : ℝ) : TimeL2 T ≃ₗᵢ[ℂ] SlabL2 T :=
  (Fourier.ProductL2.interval ℂ ℂ (Icc 0 T) 2).symm

theorem joint_ae (f : TimeL2 T) :
    ∀ᵐ t ∂time T, (fun x => joint T f (t,x)) =ᵐ[volume] f t := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
    (Fourier.separable_euclidean_L2 2 ℝ).1
  apply Fourier.ProductL2.eq_iff.mp
  exact (joint T).symm_apply_apply f

theorem joint_enorm (f : TimeL2 T) : ‖joint T f‖ₑ = ‖f‖ₑ := by
  rw [← ofReal_norm,LinearIsometryEquiv.norm_map,ofReal_norm]

theorem slab_reconstruct (h : D T ℂ) (hh : P C h < ⊤) :
    ∃ (f : ℕ → SlabL2 T) (g : SlabL2 T),
      (∀ j, SlabLocalized T 1 j (f j)) ∧ (∀ j, ‖f j‖ₑ = blockSize C 2 h j) ∧
      HasSum f g ∧ ‖g‖ₑ ≤ P C h ∧
      ∀ᵐ t ∂time T, l2 ℂ (slice volume g t) = h t := by
  obtain ⟨F,G,hF,_,hS,hG,hg⟩ := reconstruct C h hh
  refine ⟨fun j => joint T (F j),joint T G,fun j => ?_,fun j => ?_,
    hS.map (joint T).toLinearEquiv.toLinearMap (joint T).continuous,
    (joint_enorm G).trans_le hG,?_⟩
  · refine ⟨Lp.aestronglyMeasurable _,?_⟩
    filter_upwards [joint_ae (F j),hF j] with t ht he
    rw [he] at ht
    exact ⟨_,ht.symm,block_localized C j (h t)⟩
  · rw [joint_enorm,Lp.enorm_def,eLpNorm_congr_ae (hF j)]
    rfl
  · filter_upwards [joint_ae G,hg] with t ht he
    rw [Fourier.ProductL2.slice_of_ae ht]
    exact he.2.2

end IntegratedProduct
end Curvature.Sharp
