import Curvature.Geometry.RicciFrames
import Curvature.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Coordinate divergence of a positive metric

For `st:fm109-2:divergence-curvature`, on a domain which can have faces.
Derivatives are taken within the domain. At interior points the trace of
the connection is the logarithmic derivative of the volume density, so
the weighted divergence is a sum of coordinate derivatives.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {h : E → Form E}
    {Y : E → E} {z : E}

/-- A smooth positive metric, up to the faces of its domain. -/
structure IsPositiveOn (h : E → Form E) (D : Set E) : Prop where
  smooth : ContDiffOn ℝ ∞ h D
  symm : ∀ z ∈ D, ∀ v w, h z v w = h z w v
  positive : ∀ z ∈ D, ∀ v, v ≠ 0 → 0 < h z v v

/-- The Levi-Civita connection, with metric derivatives within the domain. -/
def connectionWithin (h : E → Form E) (D : Set E) (z : E) : Lin E (Lin E E) :=
  (ContinuousLinearMap.compL ℝ E (Lin E ℝ) E (h z).inverse).comp
    (koszul (fderivWithin ℝ h D z))

/-- The covariant derivative of a vector field, as a map of the direction. -/
def covWithin (h : E → Form E) (D : Set E) (Y : E → E) (z : E) : Lin E E :=
  fderivWithin ℝ Y D z + (connectionWithin h D z).flip (Y z)

theorem covWithin_apply (v : E) :
    covWithin h D Y z v = fderivWithin ℝ Y D z v + connectionWithin h D z v (Y z) := rfl

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)

/-- The divergence is the trace of the covariant derivative. -/
def divergenceWithin (h : E → Form E) (D : Set E) (Y : E → E) (z : E) : ℝ :=
  traceL (covWithin h D Y z)

/-- The square root of the coordinate determinant. -/
def rootDet (B : Form E) : ℝ := √(gram B b).det

/-- The metric volume in the coordinates of a basis of unit volume. -/
def metricVolume [MeasureSpace E] (h : E → Form E) (D : Set E) : Measure E :=
  (volume.restrict D).withDensity fun z => ENNReal.ofReal (rootDet b (h z))

/-- The divergence is the usual sum over any orthonormal frame. -/
theorem divergenceWithin_ortho {e : Basis ι ℝ E}
    (he : ∀ i j, h z (e i) (e j) = if i = j then 1 else 0) :
    divergenceWithin h D Y z = ∑ i, h z (covWithin h D Y z (e i)) (e i) := by
  rw [divergenceWithin,traceL_eq_sum _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← e.sum_repr (covWithin h D Y z (e i))]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,he,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

namespace IsPositiveOn

omit [FiniteDimensional ℝ E] in
theorem gram_pos (hh : IsPositiveOn h D) (hz : z ∈ D) : (gram (h z) b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_)
    fun v hv => ?_
  · rw [star_trivial,gram_apply,gram_apply,hh.symm z hz]
  · have hne : ∑ i, v i • b i ≠ 0 := fun h₀ => hv <| funext fun i => by
      have := congrArg (fun u => b.repr u i) h₀
      simpa [Finsupp.single_apply] using this
    refine (hh.positive z hz _ hne).trans_eq ?_
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,dotProduct,Matrix.mulVec,
      gram_apply,Finset.mul_sum,star_trivial]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [FiniteDimensional ℝ E] in
theorem rootDet_pos (hh : IsPositiveOn h D) (hz : z ∈ D) : 0 < rootDet b (h z) :=
  Real.sqrt_pos.mpr (hh.gram_pos b hz).det_pos

theorem inside (hh : IsPositiveOn h D) : IsMetricOn h (interior D) := by
  refine ⟨isOpen_interior,hh.smooth.mono interior_subset,
    fun z hz => hh.symm z (interior_subset hz),fun z hz => ?_⟩
  refine Form.invertible_of_injective fun u v huv => by_contra fun hne => ?_
  have h₀ : h z (u-v) = 0 := by rw [map_sub,huv,sub_self]
  exact (hh.positive z (interior_subset hz) _ (sub_ne_zero.mpr hne)).ne'
    (DFunLike.congr_fun h₀ (u-v))

omit [FiniteDimensional ℝ E] in
theorem rootDet_smooth (hh : IsPositiveOn h D) :
    ContDiffOn ℝ ∞ (fun z => rootDet b (h z)) D := by
  have hd : ContDiffOn ℝ ∞ (fun y => (gram (h y) b).det) D := by
    simp only [Matrix.det_apply',gram_apply]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ =>
      (hh.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  exact hd.sqrt fun z hz => (hh.gram_pos b hz).det_pos.ne'

omit [FiniteDimensional ℝ E] in
private theorem line_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (v : E) (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
  have hc : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)
  have h : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 hc

/-- Contract metric compatibility against the inverse Gram matrix. -/
theorem gram_trace {U : Set E} (hg : IsMetricOn h U) (hz : z ∈ U) (v : E) :
    ((gram (h z) b)⁻¹ * gram (fderiv ℝ h z v) b).trace = 2 * traceL (christoffel h z v) := by
  rw [traceL_eq_sum _ b,Matrix.trace,two_mul]
  simp only [Matrix.diag_apply,Matrix.mul_apply,gram_apply,hg.compatible hz,mul_add,
    Finset.sum_add_distrib,hg.coord_inverse_gram hz b]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [hg.inverse_gram_symm hz b k i]
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [hg.symm z hz (b k)]

/-- The trace of the connection is the logarithmic derivative of the density. -/
theorem rootDet_deriv (hh : IsPositiveOn h D) (hz : z ∈ interior D) (v : E) :
    fderiv ℝ (fun y => rootDet b (h y)) z v = traceL (christoffel h z v) * rootDet b (h z) := by
  have hg := hh.inside
  have hs := interior_subset hz
  have hn := mem_interior_iff_mem_nhds.mp hz
  have hc₀ : z + (0:ℝ) • v = z := by simp
  have hG := line_derivative v ((hh.smooth.contDiffAt hn).differentiableAt (by simp))
  have hA : HasDerivAt (fun t : ℝ => gram (h (z + t • v)) b) (gram (fderiv ℝ h z v) b) 0 := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simp only [gram_apply]
    simpa using (hG.clm_apply (hasDerivAt_const 0 (b i))).clm_apply (hasDerivAt_const 0 (b j))
  have hp := (hh.gram_pos b hs).det_pos
  have hd := hasDerivAt_det hA (by rw [hc₀]; exact hp.ne')
  rw [hc₀,gram_trace b hg hz] at hd
  have hr := hd.sqrt (by rw [hc₀]; exact hp.ne')
  rw [hc₀] at hr
  have hl := line_derivative v
    (((hh.rootDet_smooth b).contDiffAt hn).differentiableAt (by simp))
  rw [hl.unique hr,rootDet]
  have hq : √(gram (h z) b).det ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

/-- The weighted divergence at an interior point, as coordinate derivatives. -/
theorem divergence_density (hh : IsPositiveOn h D) (hz : z ∈ interior D)
    (hY : DifferentiableAt ℝ Y z) :
    divergenceWithin h D Y z * rootDet b (h z) =
      ∑ i, fderiv ℝ (fun y => rootDet b (h y) * b.repr (Y y) i) z (b i) := by
  have hn := mem_interior_iff_mem_nhds.mp hz
  have hg := hh.inside
  have hJ := ((hh.rootDet_smooth b).contDiffAt hn).differentiableAt (by simp)
  let L : ι → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  have hc : covWithin h D Y z = fderiv ℝ Y z + christoffel h z (Y z) := by
    ext v
    rw [covWithin_apply,connectionWithin,fderivWithin_of_mem_nhds hn,fderivWithin_of_mem_nhds hn]
    change _ = _ + christoffel h z (Y z) v
    rw [← hg.christoffel_symm hz v]
    rfl
  have he (i : ι) : fderiv ℝ (fun y => rootDet b (h y) * b.repr (Y y) i) z (b i) =
      rootDet b (h z) * b.repr (fderiv ℝ Y z (b i)) i +
        b.repr (Y z) i * fderiv ℝ (fun y => rootDet b (h y)) z (b i) := by
    have hl : HasFDerivAt (fun y => b.repr (Y y) i) ((L i).comp (fderiv ℝ Y z)) z :=
      (L i).hasFDerivAt.comp z hY.hasFDerivAt
    rw [(hJ.hasFDerivAt.fun_mul hl).fderiv]
    rfl
  have hv : fderiv ℝ (fun y => rootDet b (h y)) z (Y z) =
      ∑ i, b.repr (Y z) i * fderiv ℝ (fun y => rootDet b (h y)) z (b i) := by
    conv_lhs => rw [← b.sum_repr (Y z)]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [divergenceWithin,hc,map_add,add_mul,← hh.rootDet_deriv b hz,hv,traceL_eq_sum _ b]
  simp only [he,Finset.sum_add_distrib,Finset.sum_mul,mul_comm (rootDet b (h z))]

end IsPositiveOn

end Curvature.Chart
