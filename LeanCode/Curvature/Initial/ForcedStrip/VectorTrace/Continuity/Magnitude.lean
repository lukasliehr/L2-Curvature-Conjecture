import Curvature.Initial.ForcedStrip.VectorTrace.Basic
import Curvature.Alignment.MatrixRoots

/-!
# Continuity of tensor norms

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Work with
the orthonormal components before taking the norm, which need only
be continuous at the zeros of the tensor.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field form Mat coord)
open Continuity (invRoot)
open Norms (dual change magnitude)

variable {P : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum P CL ε g k F) {r t : ℕ} {T : Ambient → AmbientTensor r t}
include H

theorem magnitude_continuous_of_smooth (hT : ContDiffOn ℝ ∞ T (F.S w)) :
    ContinuousOn (magnitude g T) (F.S w) := by
  have ht := Alignment.MatrixRoots.field_smooth
    (H.ambient.data.metric.contDiffOn (s := F.S w)) (fun x _ => H.ambient.data.positive x)
  suffices ContDiffOn ℝ ∞ (fun x => change (dual (g x)) (invRoot (g x)) (T x)) (F.S w) from
    this.continuousOn.norm
  apply (contDiffOn_piLp 2).mpr
  intro i
  simp only [Norms.change_apply,Norms.matrix_apply]
  refine ContDiffOn.sum fun j _ =>
    (ContDiffOn.mul (contDiffOn_prod fun l _ => ?_) (contDiffOn_prod fun l _ => ?_)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hT)
  · exact (coord _ _).contDiff.comp_contDiffOn ht.1
  · exact (coord _ _).contDiff.comp_contDiffOn ht.2

theorem magnitude_continuous (hT : Regular (F.S w) T) :
    ContinuousOn (magnitude g T) (F.S w) :=
  magnitude_continuous_of_smooth H hT.smooth

end Curvature.Initial.ForcedStrip.VectorTrace
