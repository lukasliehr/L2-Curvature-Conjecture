import Curvature.Optical.CutRestriction.Regular
import Curvature.Geometry.OpticalBasic.LocalMetric

/-!
# Intrinsic contractions in a cut frame

For `st:closure-frame:cut` the pointwise contractions take place
in an arbitrary orthonormal basis. Differentiating the trace uses
the covariant product rule for the intrinsic pairing and parallelism
of the metric. No frame away from the point is needed.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutLevel

open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (C : CutLevel E M) {v : ℝ} {p : C.level v}
    {e : Basis (Fin 2) ℝ (C.tangent p)}

local notation "P" => 𝓘(ℝ,Plane)
attribute [local instance] finite

def cutFlat (p : C.level v) : C.tangent p ≃ₗ[ℝ] Dual ℝ (C.tangent p) :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  (C.riemannian v).flat p

theorem cutFlat_apply (p : C.level v) (x y : C.tangent p) :
    C.cutFlat p x y = C.γ v p x y := rfl

variable (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)

include he

theorem pair_slots (A B : Tensor (C.tangent p) 0 2) :
    Tensor.metricPair (C.cutFlat p) 0 2 A B =
      ∑ i, ∑ j, bilinear A (e i) (e j) * bilinear B (e i) (e j) := by
  have hh (i j) : C.cutFlat p (e i) (e j) = if i = j then 1 else 0 := he i j
  rw [Tensor.metricPair_ortho hh,Bochner.sum_rank_two]
  have h (G : Tensor (C.tangent p) 0 2) (i j) :
      Tensor.components e 0 2 G (Fin.elim0,![i,j]) = bilinear G (e i) (e j) := by
    rw [Tensor.components_eq_evaluate,Subsingleton.elim (e.dualBasis ∘ Fin.elim0) Fin.elim0]
    change value G _ = _
    rw [value_two]
    rfl
  simp only [h]

theorem trace_slots (A : Tensor (C.tangent p) 0 2) :
    Tensor.metricPair (C.cutFlat p) 0 2 A (Tensor.ofBilinear (C.cutFlat p).toLinearMap) =
      ∑ i, bilinear A (e i) (e i) := by
  have hh (i j) : (C.cutFlat p).toLinearMap (e i) (e j) = if i = j then 1 else 0 := he i j
  rw [C.pair_slots he]
  simp only [bilinear_ofBilinear,hh,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]

theorem trace_eq (H : C.CovField v 2) :
    C.trace H p = ∑ i, bilinear (H p) (e i) (e i) :=
  C.trace_slots he (H p)

theorem pairing_eq (H G : C.CovField v 2) :
    C.pairing H G p =
      ∑ i, ∑ j, bilinear (H p) (e i) (e j) * bilinear (G p) (e i) (e j) :=
  C.pair_slots he (H p) (G p)

theorem dual_coords (l : Dual ℝ (C.tangent p)) (i : Fin 2) :
    e.repr ((C.cutFlat p).symm l) i = l (e i) := by
  rw [← he.coord]
  exact DFunLike.congr_fun ((C.cutFlat p).apply_symm_apply l) (e i)

theorem dot_eq (H : C.CovField v 2) (f : C.CovField v 1) (x : C.tangent p) :
    C.dot H f p x = ∑ i, bilinear (H p) x (e i) * oneFormEquiv _ (f p) (e i) := by
  change bilinear (H p) x ((C.cutFlat p).symm (oneFormEquiv _ (f p))) = _
  rw [← e.sum_repr ((C.cutFlat p).symm _),map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,C.dual_coords he,smul_eq_mul,mul_comm]

theorem dP_trace {W : Set (C.level v)} {H : C.CovField v 2} (hW : IsOpen W)
    (hp : p ∈ W) (hH : C.Regular H W) (x : C.tangent p) :
    C.dP (C.trace H) p x = ∑ i, bilinear (C.covariant H p x) (e i) (e i) := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  let X : Curvature.TangentField Plane (C.level v) := fun _ => (x : Plane)
  let g := (C.riemannian v).toSmoothMetric
  have hh := Tensor.act_metricPair_on g X hW hp (F := H)
    (b := basis) hH (Optical.regular_mono (Tensor.smooth_metric g basis) (subset_univ W))
  rw [Tensor.covAlong,Tensor.covAlong,Tensor.covAt_metric,map_zero,add_zero] at hh
  exact hh.trans (C.trace_slots he (C.covariant H p x))

end Curvature.Optical.CutLevel
