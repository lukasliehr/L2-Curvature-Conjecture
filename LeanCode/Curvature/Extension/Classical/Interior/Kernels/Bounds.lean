import Curvature.Extension.Classical.Interior.Kernels.Defs
import Curvature.Extension.Radial.LocalIntegral
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Local integrability and smoothness of the paired kernel

The first slot has homogeneity −1 and the second −2. Separate them
before applying any homogeneous bound. The original source and target
carry the full Hilbert pair norms throughout.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

abbrev KernelValue := SourceValue →L[ℝ] CorrectionValue

private abbrev continuousENormOf (F : Type*) [NormedAddCommGroup F] :
    ContinuousENorm F := inferInstance

abbrev kernelENorm : ContinuousENorm KernelValue := continuousENormOf KernelValue

attribute [local instance] kernelENorm

namespace Kernels

private abbrev BasisIndex := Fin (Module.finrank ℝ SourceValue)

private def sample : KernelValue →ₗ[ℝ] (BasisIndex → MatArray × MatArray) where
  toFun L i := let z := L (Module.finBasis ℝ SourceValue i)
               (z.fst.val, z.snd.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pair_ext {u v : CorrectionValue} (h : entries u.fst.val = entries v.fst.val)
    (k : entries u.snd.val = entries v.snd.val) : u = v :=
  (WithLp.equiv 2 (Sym × Sym0)).injective
    (Prod.ext (Subtype.ext (entries.injective h)) (Subtype.ext (entries.injective k)))

private theorem sample_injective : Function.Injective sample := by
  intro L M he
  have hh : L.toLinearMap = M.toLinearMap := by
    refine (Module.finBasis ℝ SourceValue).ext fun i => ?_
    have h := congrFun he i
    exact (WithLp.equiv 2 (Sym × Sym0)).injective (Prod.ext
      (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hh x

theorem operator_smooth {F : X → KernelValue} {x : X}
    (h : ∀ u i j, ContDiffAt ℝ ∞ (fun z => entries (F z u).fst.val i j) x)
    (k : ∀ u i j, ContDiffAt ℝ ∞ (fun z => entries (F z u).snd.val i j) x) :
    ContDiffAt ℝ ∞ F x := by
  have hs : ContDiffAt ℝ ∞ (sample ∘ F) x := by
    refine contDiffAt_pi.mpr fun i => ContDiffAt.prodMk ?_ ?_
    · apply (contDiffAt_piLp 2).mpr
      exact fun ij => h (Module.finBasis ℝ SourceValue i) ij.1 ij.2
    · apply (contDiffAt_piLp 2).mpr
      exact fun ij => k (Module.finBasis ℝ SourceValue i) ij.1 ij.2
  have he : sample.leftInverse.toContinuousLinearMap ∘ (sample ∘ F) = F :=
    funext fun _ => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr sample_injective) _
  have hh := ContDiffAt.comp (G := KernelValue) (g := sample.leftInverse.toContinuousLinearMap)
    x (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := BasisIndex → MatArray × MatArray)
      (F := KernelValue) (n := ∞)
      sample.leftInverse.toContinuousLinearMap).contDiffAt hs
  rwa [he] at hh

def highInput : SourceValue →L[ℝ] SourceValue :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ ℝ X).prod 0)

def lowInput : SourceValue →L[ℝ] SourceValue :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).symm.toContinuousLinearMap.comp
    ((0 : SourceValue →L[ℝ] ℝ).prod (WithLp.sndL 2 ℝ ℝ X))

def high (a : Radial.Dir) (z : X) : KernelValue := (pairedKernel a z).comp highInput

def low (a : Radial.Dir) (z : X) : KernelValue := (pairedKernel a z).comp lowInput

theorem split (a : Radial.Dir) : pairedKernel a = high a + low a := by
  funext z
  apply ContinuousLinearMap.ext
  intro u
  change _ = pairedKernel a z (highInput u) + pairedKernel a z (lowInput u)
  rw [← map_add]
  congr 1
  apply (WithLp.equiv 2 (ℝ × X)).injective
  change (u.fst, u.snd) = (u.fst + 0, 0 + u.snd)
  rw [add_zero, zero_add]

theorem high_first (a : Radial.Dir) (z : X) (u : SourceValue) (i j : Spatial) :
    entries (high a z u).fst.val i j = u.fst * Radial.K₂ a z 1 i j := by
  change Radial.K₂ a z u.fst i j = _
  rw [Radial.K₂_apply, Radial.K₂_apply, one_smul, Matrix.smul_apply, smul_eq_mul]

theorem high_second (a : Radial.Dir) (z : X) (u : SourceValue) :
    entries (high a z u).snd.val = 0 := (Radial.K₁ a z).map_zero

theorem low_first (a : Radial.Dir) (z : X) (u : SourceValue) :
    entries (low a z u).fst.val = 0 := (Radial.K₂ a z).map_zero

theorem low_second (a : Radial.Dir) (z : X) (u : SourceValue) (i j : Spatial) :
    entries (low a z u).snd.val i j =
      ∑ k, u.snd k * Radial.kernelColumn a k z i j := by
  change Radial.K₁ a z u.snd i j = _
  simp only [Radial.K₁_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem high_smooth (a : Radial.Dir) (z : X) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (high a) z := by
  refine operator_smooth (fun u i j => ?_) (fun u i j => ?_)
  · simp only [high_first]
    exact contDiffAt_const.mul ((Radial.K₂_entries a i j).2.2.1 z hz)
  · simp only [high_second]
    exact contDiffAt_const

theorem low_smooth (a : Radial.Dir) (z : X) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (low a) z := by
  refine operator_smooth (fun u i j => ?_) (fun u i j => ?_)
  · simp only [low_first]
    exact contDiffAt_const
  · simp only [low_second]
    exact ContDiffAt.sum fun k _ => contDiffAt_const.mul ((Radial.K₁_entries a k i j).2.2.1 z hz)

theorem high_homogeneous (a : Radial.Dir) : Radial.Homogeneous (-1) (high a) := by
  intro t ht x hx
  apply ContinuousLinearMap.ext
  intro u
  refine pair_ext ?_ ?_
  · apply Matrix.ext
    intro i j
    rw [high_first]
    change _ = t ^ (-1 : ℤ) * entries (high a x u).fst.val i j
    have h := (Radial.K₂_entries a i j).1 t ht x hx
    dsimp only at h
    rw [high_first, h, smul_eq_mul, mul_left_comm]
  · change _ = t ^ (-1 : ℤ) • entries (high a x u).snd.val
    rw [high_second, high_second, smul_zero]

theorem low_homogeneous (a : Radial.Dir) : Radial.Homogeneous (-2) (low a) := by
  intro t ht x hx
  apply ContinuousLinearMap.ext
  intro u
  refine pair_ext ?_ ?_
  · change _ = t ^ (-2 : ℤ) • entries (low a x u).fst.val
    rw [low_first, low_first, smul_zero]
  · apply Matrix.ext
    intro i j
    change _ = t ^ (-2 : ℤ) * entries (low a x u).snd.val i j
    rw [low_second, low_second, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := (Radial.K₁_entries a k i j).1 t ht x hx
    dsimp only at h
    rw [h, smul_eq_mul, mul_left_comm]

theorem high_zero (a : Radial.Dir) : high a 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  refine pair_ext ?_ (high_second _ _ _)
  apply Matrix.ext
  intro i j
  rw [high_first, (Radial.K₂_entries a i j).2.1, mul_zero]
  rfl

theorem low_zero (a : Radial.Dir) : low a 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  refine pair_ext (low_first _ _ _) ?_
  apply Matrix.ext
  intro i j
  rw [low_second]
  exact Finset.sum_eq_zero fun k _ => by rw [(Radial.K₁_entries a k i j).2.1, mul_zero]

end Kernels
open Kernels

theorem pairedKernel_smooth_off (a : Radial.Dir) (z : X) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (pairedKernel a) z := by
  rw [Kernels.split]
  exact (high_smooth a z hz).add (low_smooth a z hz)

private theorem local_add {F : Type*} [NormedAddCommGroup F] {f g : X → F}
    (h : LocallyIntegrable f volume) (k : LocallyIntegrable g volume) :
    LocallyIntegrable (f + g) volume := h.add k

theorem pairedKernel_locallyIntegrable (a : Radial.Dir) :
    LocallyIntegrable (pairedKernel a) volume := by
  rw [Kernels.split]
  exact local_add (F := KernelValue) (Radial.homogeneous_locallyIntegrable (d := 2) (.inr rfl)
    (high_homogeneous a) (high_zero a) (high_smooth a))
    (Radial.homogeneous_locallyIntegrable (d := 1) (.inl rfl)
      (low_homogeneous a) (low_zero a) (low_smooth a))

theorem pairedKernel_away (a : Radial.Dir) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, 1 ≤ ‖z‖ → ‖pairedKernel a z‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := Radial.homogeneous_size (d := 2)
    (high_homogeneous a) (high_zero a) (high_smooth a)
  obtain ⟨B, hB, k⟩ := Radial.homogeneous_size (d := 1)
    (low_homogeneous a) (low_zero a) (low_smooth a)
  refine ⟨C + B, by linarith, fun z hz => ?_⟩
  rw [Kernels.split, Pi.add_apply]
  refine (norm_add_le (high a z) (low a z)).trans (add_le_add ((h z).trans ?_) ((k z).trans ?_))
  · exact mul_le_of_le_one_right (zero_le_one.trans hC)
      (Real.rpow_le_one_of_one_le_of_nonpos hz (by norm_num))
  · exact mul_le_of_le_one_right (zero_le_one.trans hB)
      (Real.rpow_le_one_of_one_le_of_nonpos hz (by norm_num))

end Curvature.Extension.Classical.Interior
