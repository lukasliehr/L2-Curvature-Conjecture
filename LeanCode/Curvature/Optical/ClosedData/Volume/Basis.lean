import Curvature.Optical.ClosedData.Basic
import Curvature.Bel.BoundaryAlgebra.Gram

/-!
# Four-volume in positive coordinates

The spatial coordinate change fixes the first (time) factor. Only the
chosen chart basis needs to be positive.
-/

open Module
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation.OrientedVolume

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem volume_map (F : V ≃ₗ[ℝ] Dual ℝ V) (L : V ≃ₗ[ℝ] W)
    (b : Basis Slot ℝ W) {o : Orientation ℝ V Slot}
    (hb : (b.map L.symm).orientation = o)
    (G : W → W → ℝ) (hg : ∀ u v, F u v = G (L u) (L v)) (u : Slot → V) :
    Bel.volume F o u =
      Real.sqrt |(Matrix.of fun i j => G (b i) (b j)).det| * b.det (L ∘ u) := by
  have he : LinearMap.BilinForm.toMatrix (b.map L.symm) F.toLinearMap =
      Matrix.of fun i j => G (b i) (b j) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,Matrix.of_apply,Basis.map_apply,Basis.map_apply]
    exact (hg _ _).trans (by rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply])
  rw [Bel.volume_eq F hb,Bel.volumeIn,AlternatingMap.smul_apply,smul_eq_mul,he,Basis.det_map,LinearEquiv.symm_symm]

theorem map_timeFirst (L : V ≃ₗ[ℝ] W) (b : Basis (Fin 3) ℝ W) :
    (timeFirst b).map ((LinearEquiv.refl ℝ ℝ).prodCongr L).symm =
      timeFirst (b.map L.symm) := by
  ext i : 1
  cases i using Fin.cases
  · rw [Basis.map_apply,timeFirst_zero,timeFirst_zero]
    exact Prod.ext rfl (map_zero L.symm)
  · rw [Basis.map_apply,timeFirst_succ,timeFirst_succ,Basis.map_apply]
    rfl

theorem volume_abs [FiniteDimensional ℝ V] {F : V ≃ₗ[ℝ] Dual ℝ V} (o : Orientation ℝ V Slot) (u : Slot → V)
    (hd : finrank ℝ V = 4) (h : ∀ i j, F (u i) (u j) =
      if i = j then (if i = 0 then -1 else 1) else 0) :
    |Bel.volume F o u| = 1 := by
  rw [Bel.BoundaryAlgebra.volume_gram_dim F o hd]
  have he : (Matrix.of fun i j => F (u i) (u j)) = WeylArray.lorentz := by
    ext i j
    exact (h i j).trans (Matrix.diagonal_apply WeylArray.sign i j).symm
  rw [he,WeylArray.lorentz,Matrix.det_diagonal,Fin.prod_univ_four]
  norm_num +decide [WeylArray.sign]

end Curvature.Optical.ClosedData
