import Curvature.Bel.Region.Flat
import Curvature.Bel.Phase.Disintegrate
import Curvature.Bel.Cuts.FaceDensity.Flux

/-!
# The optical weight as a transverse insertion

Lemma 19.39 (`st:fd021-1:phase`). At every point of the allowed
side the tangent columns span the orthogonal hyperplane of the
generator. The absolute density is that of Lemma 19.23 with T
as the normalized transversal.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase

variable {R : OpticalChart} {P : Phase R} {v : ℝ} {y : ChartSpace}
    (C : (P.ambient v).Param)

theorem ambient_deriv {p : ChartPoint} (hp : p ∈ R.O) :
    fderiv ℝ (P.ambient v).f p = fderivWithin ℝ P.u R.O p :=
  (P.defining_deriv v (P.subset hp)).trans (P.extension_deriv hp)

theorem span_tangent (hy : y ∈ C.Y) (hp : C.X y ∈ R.O) :
    Submodule.span ℝ (range (C.tangent y)) = LinearMap.ker (R.flat hp (P.L (C.X y))) := by
  rw [C.span_tangent hy,ambient_deriv hp,P.tangent hp]
  rfl

theorem transverse_density (hy : y ∈ C.Y) (hp : C.X y ∈ R.O) :
    BoundaryAlgebra.weight (R.flat hp) (R.T (C.X y)) (C.tangent y) =
      R.density (C.X y) / P.b (C.X y) * C.density y := by
  let p := C.X y
  let T := R.T p
  let V := fun x => R.density x • R.T x
  have he : fderiv ℝ (P.ambient v).f p T = -(P.b p)⁻¹ := by
    rw [ambient_deriv hp,P.differential _ hp,P.pair hp,mul_neg_one]
  have hx : fderiv ℝ (P.ambient v).f p T < 0 := by
    rw [he]; exact neg_neg_of_pos (inv_pos.mpr (P.positive p hp))
  have hs := C.signed_det hy (R.flat hp) Region.basis.orientation (R.symm hp)
    T T V hx (by rw [R.flat_density hp])
  have ht := (BoundaryAlgebra.signed_density (R.flat hp) Region.basis.orientation Region.dimension
    T T (P.L p) T (C.tangent y) (span_tangent C hy hp) (P.pair hp)
    (R.symm hp)).1 ((P.pair hp).trans_lt neg_one_lt_zero)
  have hn : R.flat hp T (P.L p) = -1 := neg_eq_iff_eq_neg.mp (P.normalized p hp)
  rw [hn,neg_neg,one_mul] at ht
  have hd : C.density y = |(fderiv ℝ C.e (0,y)).det| := by
    unfold Cuts.Level.Param.density Cuts.Level.Param.full
    rw [Cuts.split_zero]
    exact congrArg abs (LinearMap.det_conj (fderiv ℝ C.e (0,y)).toLinearMap
      Einstein.spacetime.toLinearEquiv)
  rw [← ht,hs,hd]
  change -(fderiv ℝ (P.ambient v).f p (R.density p • T)) * _ = _
  rw [map_smul,smul_eq_mul,he,div_eq_mul_inv,mul_neg,neg_neg]

end Curvature.Bel.Phase
