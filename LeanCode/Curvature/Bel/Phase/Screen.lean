import Curvature.Bel.Phase.Gram

/-!
# Screen columns and the lapse factor, including the cap

Lemma 19.39 (`st:fd021-1:phase`). The time column differs from the
lapse times the generator by a combination of the two screen columns.
Use the same determinant identity as for the interior null boundary.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase.Patch

open Sobolev (axis)

variable {R : OpticalChart} {P : Phase R} {v : ℝ} (C : Patch P v) {y : ChartSpace}

theorem time_column (hy : y ∈ C.ambientParam.Y) (u : ChartSpace) :
    (fderiv ℝ C.ambientParam.e (0,y) (0,u)).1 = u 0 := by
  let A := ContinuousLinearMap.fst ℝ ℝ ChartSpace
  let B := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Spatial)).comp
    (ContinuousLinearMap.snd ℝ ℝ ChartSpace)
  have he : A ∘ C.ambientParam.e =ᶠ[𝓝 ((0:ℝ),y)] B := by
    filter_upwards [C.ambientParam.e.open_source.eventually_mem
      (C.ambientParam.zero_mem hy)] with z hz
    exact C.time _ hz.2
  have hd := (C.ambientParam.smooth.contDiffAt
    (C.ambientParam.e.open_source.mem_nhds (C.ambientParam.zero_mem hy))).differentiableAt (by simp)
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [(A.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv,B.hasFDerivAt.fderiv] at hh
  exact DFunLike.congr_fun hh (0,u)

theorem generator_span (hy : y ∈ C.ambientParam.Y) (hp : C.ambientParam.X y ∈ R.O) :
    let p := C.ambientParam.X y
    let Y := C.ambientParam.tangent y
    Y 0 - R.n p • P.L p ∈ Submodule.span ℝ ({Y 1,Y 2} : Set ChartPoint) := by
  intro p Y
  let A := (fderiv ℝ C.ambientParam.e (0,y)).comp (ContinuousLinearMap.inr ℝ ℝ ChartSpace)
  obtain ⟨⟨t,z⟩,hz⟩ := C.ambientParam.derivative_surjective hy (P.L p)
  have ht := C.ambientParam.derivative hy (t,z)
  rw [hz,ambient_deriv hp,P.differential _ hp,P.null _ hp,mul_zero] at ht
  change 0 = t at ht
  subst t
  change A z = P.L p at hz
  have ht : (axis 0 - R.n p • z : ChartSpace) 0 = 0 := by
    have hc : (A z).1 = z 0 := C.time_column hy z
    have hl := P.time hp
    rw [← hz] at hl
    change R.n p * (A z).1 = 1 at hl
    simp [axis,← hc,hl]
  let w := axis 0 - R.n p • z
  have h : A w ∈ Submodule.span ℝ ({Y 1,Y 2} : Set ChartPoint) := by
    rw [← Sobolev.sum_coord_axis w,Fin.sum_univ_three,show w 0 = 0 from ht,
      zero_smul,zero_add,map_add,map_smul,map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  rw [show w = axis 0 - R.n p • z from rfl,map_sub,map_smul,hz] at h
  exact h

def areaGram (y : ChartSpace) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Y := C.ambientParam.tangent y
  Matrix.of fun i j => R.g (C.ambientParam.X y) (Y i.succ) (Y j.succ)

theorem screen_orthogonal (hy : y ∈ C.ambientParam.Y) (hp : C.ambientParam.X y ∈ R.O)
    (i : Fin 2) :
    let p := C.ambientParam.X y
    let Y := C.ambientParam.tangent y i.succ
    R.g p (R.T p) Y = 0 ∧ R.g p (P.L p) Y = 0 := by
  intro p Y
  constructor
  · rw [R.spatial_iff hp]
    exact (C.time_column hy (axis i.succ)).trans (by simp [axis])
  · change Y ∈ LinearMap.ker (R.flat hp (P.L p))
    rw [← span_tangent C.ambientParam hy hp]
    exact Submodule.subset_span (mem_range_self _)

theorem area_det_nonneg (hy : y ∈ C.ambientParam.Y) (hp : C.ambientParam.X y ∈ R.O) :
    0 ≤ (C.areaGram y).det := by
  let p := C.ambientParam.X y
  let Y (i : Fin 2) := C.ambientParam.tangent y i.succ
  obtain ⟨b,hb,ht⟩ := R.adapted hp
  have ho (i : Fin 2) : R.flat hp (Y i) (b 0) = 0 := by
    rw [ht,R.flat_apply,R.symm hp]
    exact (C.screen_orthogonal hy hp i).1
  have hh := hb.ortho.cauchy (Y 0) (Y 1)
  simp only [Observer.form_apply,LinearEquiv.coe_coe,ho,mul_zero,add_zero] at hh
  rw [Matrix.det_fin_two,sub_nonneg]
  change R.g p (Y 0) (Y 1) * R.g p (Y 1) (Y 0) ≤ _
  rw [R.symm hp (Y 1) (Y 0),← sq]
  exact hh

theorem area_factor (hy : y ∈ C.ambientParam.Y) (hp : C.ambientParam.X y ∈ R.O) :
    let p := C.ambientParam.X y
    BoundaryAlgebra.weight (R.flat hp) (R.T p) (C.ambientParam.tangent y) =
      R.n p * Real.sqrt (C.areaGram y).det := by
  intro p
  let Y := C.ambientParam.tangent y
  have ha : Y = ![Y 0,Y 1,Y 2] := by funext i; fin_cases i <;> rfl
  have hb : (fun i : Fin 2 => Y i.succ) = ![Y 1,Y 2] := by funext i; fin_cases i <;> rfl
  have hB : C.areaGram y =
      Matrix.of (fun i j : Fin 2 => R.flat hp (![Y 1,Y 2] i) (![Y 1,Y 2] j)) := by
    rw [← hb]
    rfl
  have hdet := C.area_det_nonneg hy hp
  rw [hB] at hdet
  change BoundaryAlgebra.weight _ _ Y = _
  rw [hB,ha]
  exact BoundaryAlgebra.weight_null (R.flat hp) Region.dimension (R.T p) (P.L p)
    (Y 0) (Y 1) (Y 2) (R.n p) (R.unit p hp) (P.null p hp)
    (neg_eq_iff_eq_neg.mp (P.normalized p hp))
    (C.screen_orthogonal hy hp 0).1 (C.screen_orthogonal hy hp 1).1
    (C.screen_orthogonal hy hp 0).2 (C.screen_orthogonal hy hp 1).2 (R.symm hp)
    (R.lapse_pos p hp) (C.generator_span hy hp) hdet

end Curvature.Bel.Phase.Patch
