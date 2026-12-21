import Curvature.Bel.Boundary.Slicing

/-!
# The lapse factor in the null face density

Part (c) of `st:bel:boundary`. In adapted coordinates the time
column differs from the lapse times the generator by a combination
of the two spatial columns. Those columns have positive Gram matrix
because they are orthogonal to the unit timelike normal.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix
noncomputable section

namespace Curvature.Bel.Boundary

open BoundaryAlgebra
open Sobolev (axis)

private theorem plane_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : E →ₗ[ℝ] V) {v : E} (hv : v 0 = 0) :
    A v ∈ Submodule.span ℝ ({A (axis 1), A (axis 2)} : Set V) := by
  rw [← Sobolev.sum_coord_axis v,Fin.sum_univ_three,hv,zero_smul,zero_add,map_add,map_smul,map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {W T V : Along J j}
    {t n : M → ℝ} {p : M}

omit [IsManifold J 1 N] in
private theorem plane_positive (hg : IsLorentzian J g) {q : N}
    (Y : Fin 2 → TangentSpace J q) {u : TangentSpace J q}
    (hu : g q u u = -1) (hy : ∀ i, g q u (Y i) = 0) (hi : LinearIndependent ℝ Y) :
    (Matrix.of fun i k => g q (Y i) (Y k)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.IsSymm.ext fun _ _ => hg.symm _ _ _
  intro v hv
  let z := ∑ i, v i • Y i
  have hn : z ≠ 0 := fun he => hv (funext (Fintype.linearIndependent_iff.mp hi v he))
  have hz : g q u z = 0 := by simp [z,hy]
  have hp := orthogonal_positive hg hu hz hn
  rw [star_trivial]
  refine hp.trans_eq ?_
  simp only [z,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Matrix.mulVec,
    dotProduct,Matrix.of_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hg.symm q (Y j) (Y i)]
  ring

/-- Gram matrix of the two spatial columns of the adapted map. -/
def areaGram (g : BilinearField J N) (j : M → N) (C : MetricCoordinates I M) (x : E) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k => g (j (C.toFun x)) (columns J j C x i.succ) (columns J j C x k.succ)

def area (g : BilinearField J N) (j : M → N) (C : Adapted I p t) (z : Box) : ℝ :=
  Real.sqrt (areaGram g j C.coordinates (prependTime 2 z)).det

namespace Slicing

variable (σ : Slicing I g W T t n) (h : Surface I J g j W)
    (C : Adapted I p t) {x : E}

include σ

omit [FiniteDimensional ℝ F] [IsManifold J 1 N] in
theorem normal_column (hx : x ∈ C.coordinates.source) (v : E) :
    let q := C.coordinates.toFun x
    g (j q) (T q) (column J j C.coordinates x v) = -n q * v 0 := by
  intro q
  exact (σ.clock q _).trans (congrArg (-n q * ·) (C.time_derivative σ.smooth hx v))

omit [FiniteDimensional ℝ F] [IsManifold J 1 N] in
theorem normal_space (hx : x ∈ C.coordinates.source) (i : Fin 2) :
    let q := C.coordinates.toFun x
    g (j q) (T q) (columns J j C.coordinates x i.succ) = 0 := by
  dsimp only
  rw [columns,σ.normal_column C hx]
  simp [axis]

include h

theorem area_positive (hx : x ∈ C.coordinates.source) :
    (areaGram g j C.coordinates x).PosDef :=
  plane_positive h.lorentz (fun i : Fin 2 => columns J j C.coordinates x i.succ)
    (σ.unit _) (σ.normal_space C hx) ((h.independent C.coordinates hx).comp Fin.succ
      (Fin.succ_injective _))

theorem generator_span (hx : x ∈ C.coordinates.source) :
    let q := C.coordinates.toFun x
    let Y := columns J j C.coordinates x
    Y 0 - n q • W q ∈ Submodule.span ℝ ({Y 1,Y 2} : Set (TangentSpace J (j q))) := by
  intro q Y
  have hw : W q ∈ LinearMap.range (mfderiv I J j q).toLinearMap := by
    rw [h.tangent,LinearMap.mem_ker]
    exact σ.null q
  obtain ⟨u,hu⟩ := hw
  obtain ⟨v,hv⟩ := C.coordinates.paramD_surjective hx u
  let A := column J j C.coordinates x
  have he : A v = W q := (congrArg (mfderiv I J j q) hv).trans hu
  have hh : g (j q) (T q) (A v) = -n q * v 0 := σ.normal_column C hx v
  rw [he,σ.normalized] at hh
  have hv₀ : (axis 0 - n q • v : E) 0 = 0 := by
    simp [axis]
    linarith
  have he' := plane_span A.toLinearMap hv₀
  rw [map_sub,map_smul,show A.toLinearMap v = W q from he] at he'
  exact he'

theorem density_factor (hv : Normalized g W V) (hx : x ∈ C.coordinates.source) :
    h.density C.coordinates V x =
      n (C.coordinates.toFun x) * Real.sqrt (areaGram g j C.coordinates x).det := by
  let q := C.coordinates.toFun x
  let L := h.lorentz.toSmoothMetric.flat (j q)
  let Y := columns J j C.coordinates x
  letI := tangent_finite J (j q)
  have he : g (j q) (W q) (T q) = -1 :=
    (h.lorentz.symm _ _ _).trans (σ.normalized _)
  rw [h.density_eq C.coordinates hx (X := T) (hv.pairing _) he]
  change weight L (T q) Y = n q * Real.sqrt (areaGram g j C.coordinates x).det
  have ha : Y = ![Y 0,Y 1,Y 2] := by funext i; fin_cases i <;> rfl
  have hb : (fun i : Fin 2 => Y i.succ) = ![Y 1,Y 2] := by funext i; fin_cases i <;> rfl
  have hB : areaGram g j C.coordinates x =
      Matrix.of (fun i k : Fin 2 => L (![Y 1,Y 2] i) (![Y 1,Y 2] k)) := by
    rw [← hb]
    rfl
  have hdet := (σ.area_positive h C hx).det_pos.le
  rw [hB] at hdet
  rw [hB,ha]
  exact weight_null L (h.dimension _) (T q) (W q) (Y 0) (Y 1) (Y 2) (n q)
    (σ.unit q) (σ.null q) (σ.normalized q) (σ.normal_space C hx 0)
    (σ.normal_space C hx 1) (h.orthogonal q _) (h.orthogonal q _)
    (h.lorentz.symm _) (σ.positive q) (σ.generator_span h C hx) hdet

variable (hv : Normalized g W V)
include hv

theorem area_continuous : ContinuousOn (area g j C) C.domain := by
  have hc := (h.density_continuous C.coordinates hv.continuous).comp
    (prependTime 2).continuous.continuousOn (fun _ hz => C.source_mem hz)
  have hd := σ.continuous.comp_continuousOn
    (C.e.symm.continuousOn.mono C.domain_eq.le)
  refine (hc.div hd (fun z _ => (σ.positive _).ne')).congr ?_
  intro z hz
  change area g j C z = h.density C.coordinates V (prependTime 2 z) / n (C.e.symm z)
  rw [σ.density_factor h C hv (C.source_mem hz),C.param_eq,mul_div_cancel_left₀ _
    (σ.positive _).ne']
  rfl

end Slicing
end Curvature.Bel.Boundary
