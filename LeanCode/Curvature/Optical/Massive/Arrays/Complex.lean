import Curvature.Optical.Massive.Arrays.Real
import Curvature.Optical.Massive.Lists.Fourier

/-!
# Real-linear products on complex Euclidean lists

Splitting each coordinate into its real and imaginary parts gives a
real orthonormal basis of the original complex space. The extended
norm for this real structure is exactly the complex Fourier norm.
Consequently the same real bilinear estimates apply between any
combination of real and complex list spaces.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal FourierTransform
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X hSize)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Hs)
open Split (Source Target split splitPoint)
attribute [local instance] InnerProductSpace.complexToReal

variable {ι : Type*} [Fintype ι] {a B : ℝ}

theorem splitPoint_norm (v : Source ι) : ‖splitPoint ι v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply]
  change ‖(v i).re‖ ^ 2 + ‖(v i).im‖ ^ 2 = _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq,sq]

def splitBasis (ι : Type*) [Fintype ι] : OrthonormalBasis (ι × Fin 2) ℝ (Source ι) :=
  .ofRepr (LinearIsometryEquiv.ofSurjective
    (⟨(splitPoint ι).toLinearMap,splitPoint_norm⟩ : Source ι →ₗᵢ[ℝ] Target ι) (by
      intro v
      refine ⟨WithLp.toLp 2 (fun i => (⟨v (i,0),v (i,1)⟩ : ℂ)),?_⟩
      apply PiLp.ext
      rintro ⟨i,j⟩
      fin_cases j <;> rfl))

theorem realification (a : ℝ) (u : L2Class 2 (Source ι)) :
    realSize a u = hSize a (𝓕 u : L2Class 2 (Source ι)) := by
  rw [← Split.size a u]
  apply ENNReal.rpow_left_injective (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [ENNReal.rpow_two,ENNReal.rpow_two,Sharp.Euclidean.realSize_sq (splitBasis ι),
    Sharp.Euclidean.list_size]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Sharp.Euclidean.component (splitBasis ι) i u =
      Sharp.Euclidean.component (EuclideanSpace.basisFun (ι × Fin 2) ℝ) i (split u) := by
    apply Lp.ext
    filter_upwards [Sharp.Euclidean.component_ae (splitBasis ι) i u,
      Sharp.Euclidean.list_component (split u) i,Split.split_ae u] with x hx hy hz
    rw [hx,hy,hz]
    rfl
  rw [he]

theorem complex_iff (ha : 0 ≤ a) {f : X → Source ι} :
    Bound a f B ↔ ∃ u : Hs a 2 (Source ι), ‖u‖ ≤ B ∧ ⇑(Hs.physical ha u) =ᵐ[volume] f := by
  constructor
  · rintro ⟨_,u,hu,he⟩
    let v := Hs.realPhysical ha u
    have hh : hSize a (𝓕 v : L2Class 2 (Source ι)) = ‖u‖ₑ :=
      (realification _ _).symm.trans (Sharp.Euclidean.realSize_physical ha u)
    have hv : v ∈ Set.range (Hs.physical ha) := by
      rw [Hs.mem_range_physical_iff]
      exact ⟨Sobolev.weighted_measurable _ (Lp.aestronglyMeasurable _),hh.trans_lt enorm_lt_top⟩
    obtain ⟨w,hw⟩ := hv
    refine ⟨w,?_,hw.symm ▸ he⟩
    rw [← hw,Sharp.hSize_congr _ (Hs.fourier_physical ha w),Sharp.hSize_frequency] at hh
    exact (show ‖w‖ = ‖u‖ by simpa only [toReal_enorm] using congrArg ENNReal.toReal hh).trans_le hu
  · rintro ⟨u,hu,he⟩
    refine Bound.of_size ha ((norm_nonneg u).trans hu) (Hs.physical ha u) he ?_
    rw [realification,Sharp.hSize_congr _ (Hs.fourier_physical ha u),Sharp.hSize_frequency,
      ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hu

end Curvature.Optical.Massive.Arrays
