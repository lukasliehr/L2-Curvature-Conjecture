import Curvature.Initial.NormalLapseEstimate.Geometry
import Curvature.Initial.LapseRecovery.Model

/-!
# Leaf Hessian and the ambient derivative of the lapse covector

Lemma 55.3 (`st:fd069-2:differentiated`). In an orthonormal
leaf frame each of the four Hessian entries is a contraction of
the ambient derivative of v against two unit vectors. This uses
the incoming full derivative estimate without a new normal
derivative of q.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


open LocalLevels
local notation "I" => 𝓘(ℝ,Ambient)
variable {g : BilinearField 𝓘(ℝ,Ambient) Ambient} {U : Set Ambient} {u : Ambient → ℝ}
    (D : LocalLevels.Data g U u)
local notation "a" => LocalLevels.lapse g u
local notation "v" => LocalLevels.dP g u (LocalLevels.lapse g u)

def derivativeV : BilinearField I Ambient :=
  fun x => (g x).comp (D.metric.vectorDerivative v x)

theorem hessian_le (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    (D.riemannian s).tensorNorm (D.leafHessian s a x) ≤
      2 * D.metric.tensorNorm (Tensor.ofFormField (derivativeV D) x.val) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite 𝓘(ℝ,LocalLevels.Plane) x
  obtain ⟨e,he⟩ := D.exists_frame s x
  let A := D.leafHessian s a x
  let B := D.metric.tensorNorm (Tensor.ofFormField (derivativeV D) x.val)
  have he' (i j) : (D.riemannian s).flat x (e i) (e j) = if i = j then 1 else 0 := he i j
  have hi (i) : g x.val (D.incl s x (e i)) (D.incl s x (e i)) = 1 :=
    (he i i).trans (if_pos rfl)
  have hb (i j : Fin 2) : |Tensor.components e 0 2 A (Fin.elim0,![i,j])| ≤ B := by
    have hh := D.metric.form_le (derivativeV D) x.val (D.incl s x (e i)) (D.incl s x (e j))
    rw [hi,hi,Real.sqrt_one,mul_one,mul_one] at hh
    rw [Tensor.components_eq_evaluate]
    have hm : e ∘ ![i,j] = ![e i,e j] := by funext l; fin_cases l <;> rfl
    rw [hm,Subsingleton.elim (e.dualBasis ∘ Fin.elim0) Fin.elim0]
    change |Tensor.evaluate Fin.elim0 ![e i,e j] (D.leafHessian s a x)| ≤ B
    rw [← D.leaf_hessian_projected s D.smooth_lapse x]
    exact hh
  change (D.riemannian s).tensorNorm A ≤ 2 * B
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [Bochner.tensorNorm_sq,Tensor.metricPair_ortho he',Bochner.sum_rank_two]
  calc
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, B^2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        by rw [← sq,← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i j) 2
    _ = _ := by
      change _ = (2 * B)^2
      simp only [Fin.sum_univ_two]
      ring

end Curvature.Initial.NormalLapseEstimate
