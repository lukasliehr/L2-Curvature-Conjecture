import Curvature.Bel.Cuts.FaceDensity.Natural

/-!
# Eliminating one coordinate in a face chart

A specialization of `st:fd021-1:face-density` for `st:fd021-1:phase`.
When all other coordinates are retained, the derivative of the inverse
chart is the identity in the retained rows. Expanding in the first
column gives the reciprocal of the absolute defining partial.
-/

open Filter MeasureTheory Set Matrix Module
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Bel.Cuts.Level.Param

open Sobolev (Domain axis)
open FaceDensity (matrix det_matrix)

section General
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Level n V} (C : L.Param) (i : Fin (n+1)) {y : Domain n}
    (hc : ∀ z ∈ C.e.target, ∀ j, (C.e.symm z).2 j = L.euclidean z (i.succAbove j))

include hc

theorem preserved (hy : y ∈ C.Y) (v : Domain (n+1)) (j : Fin n) :
    C.full y v (i.succAbove j) = v j.succ := by
  let A := (EuclideanSpace.proj (𝕜 := ℝ) (i.succAbove j)).comp L.euclidean.toContinuousLinearMap
  let B := (EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.snd ℝ ℝ (Domain n))
  have hz := C.zero_mem hy
  have he : A ∘ C.e =ᶠ[𝓝 ((0:ℝ),y)] B := by
    filter_upwards [C.e.open_source.eventually_mem hz] with z h
    exact (hc (C.e z) (C.e.map_source h) j).symm.trans (congrArg (fun x => x.2 j)
      (C.e.left_inv h))
  have hd := (C.smooth.contDiffAt (C.e.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [(A.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv,B.hasFDerivAt.fderiv] at hh
  exact DFunLike.congr_fun hh ((LevelCoordinate.insert (0 : Fin (n+1))).symm v)

theorem first_column (hy : y ∈ C.Y) :
    C.full y (axis 0) = C.full y (axis 0) i • axis i := by
  ext j
  cases j using Fin.succAboveCases i with
  | x => simp [axis]
  | p j =>
    rw [C.preserved i hc hy]
    simp [axis,Fin.succAbove_ne]

theorem det_partial (hy : y ∈ C.Y) : (C.full y).det =
    (-1)^(i:ℕ) * C.full y (axis 0) i := by
  let D := C.full y
  let A := matrix fun k => D (axis k)
  have he : A.submatrix i.succAbove Fin.succ = 1 := by
    ext j k
    change C.full y (axis k.succ) (i.succAbove j) = _
    rw [C.preserved i hc hy]
    simp [axis,Matrix.one_apply]
  have hz (k : Fin (n+1)) (h : k ≠ i) : A k 0 = 0 := by
    change C.full y (axis 0) k = 0
    rw [C.first_column i hc hy]
    simp [axis,h]
  rw [← det_matrix,Matrix.det_succ_column_zero,Finset.sum_eq_single i]
  · change (-1)^(i:ℕ) * A i 0 * (A.submatrix i.succAbove Fin.succ).det = _
    rw [he,Matrix.det_one,mul_one]
    rfl
  · intro j _ hj
    rw [show (matrix (fun k => C.full y (axis k))) j 0 = 0 from hz j hj,mul_zero,zero_mul]
  · simp

theorem density_partial (hy : y ∈ C.Y) :
    C.density y = |fderiv ℝ L.f (C.X y) (L.euclidean.symm (axis i))|⁻¹ := by
  have hh := C.gradient_full hy (axis 0)
  rw [C.first_column i hc hy,real_inner_smul_right] at hh
  have he : C.full y (axis 0) i * fderiv ℝ L.f (C.X y) (L.euclidean.symm (axis i)) = 1 := by
    rw [← L.gradient_apply,L.euclidean.apply_symm_apply,hh]
    simp [axis]
  rw [density,C.det_partial i hc hy,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact eq_inv_of_mul_eq_one_left (by rw [← abs_mul,he,abs_one])

end General

theorem density_spatial {L : Level 2 ChartSpace} (C : L.Param)
    (hE : L.euclidean = ContinuousLinearEquiv.refl ℝ _) (i : Fin 3)
    (hc : ∀ z ∈ C.e.target, C.e.symm z = (L.f z,((LevelCoordinate.insert i).symm z).2))
    {y : Domain 2} (hy : y ∈ C.Y) :
    C.density y = |fderiv ℝ L.f (C.X y) (axis i)|⁻¹ := by
  rw [C.density_partial i _ hy,hE]
  · rfl
  · intro z hz j
    rw [hc z hz,hE]
    rfl

theorem density_spacetime {L : Level 3 ChartPoint} (C : L.Param)
    (hE : L.euclidean = Einstein.spacetime) (i : Fin 3)
    (hc : ∀ z ∈ C.e.target, C.e.symm z = (L.f z,LevelCoordinate.insert (0 : Fin 3)
      ((LevelCoordinate.insertSpatial i).symm z).2))
    {y : ChartSpace} (hy : y ∈ C.Y) :
    C.density y = |fderiv ℝ L.f (C.X y) (0,axis i)|⁻¹ := by
  have he : ∀ z ∈ C.e.target, ∀ j, (C.e.symm z).2 j =
      L.euclidean z (i.succ.succAbove j) := by
    intro z hz j
    rw [hc z hz,hE]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)]
      simp [LevelCoordinate.insert,LevelCoordinate.insertSpatial]
    | succ j =>
      have he : i.succ.succAbove j.succ = (i.succAbove j).succ := by
        fin_cases i <;> fin_cases j <;> rfl
      rw [he]
      simp [LevelCoordinate.insert,LevelCoordinate.insertSpatial]
  rw [C.density_partial i.succ he hy,hE,← Einstein.spacetime_space i,
    Einstein.spacetime.symm_apply_apply]

end Curvature.Bel.Cuts.Level.Param
