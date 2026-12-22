import Curvature.Elliptic.Conventions
import Curvature.Connection.Connection.Forms
import Curvature.Initial.ForcedStrip.Norms.Tensor

/-!
# Entry conventions for the reference frame

For `st:fd038-2:conventions` connections and potentials use just
the strict upper triangle after lowering. Curvature uses every
ordered quadruple. The two norms use the prescribed component
arrays and their Euclidean square sums.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Elliptic.ReferenceChart

open Connection (lower)
open Initial.ForcedStrip (AmbientTensor)

abbrev Pair := {ab : Fin 4 × Fin 4 // ab.1 < ab.2}
abbrev Entries (ι : Type*) := EuclideanSpace ℝ (ι × Pair)
abbrev CurvatureEntries := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4 × Fin 4)

def lowered {ι : Type*} (A : ι → Connection.Mat) : Entries ι :=
  WithLp.toLp 2 fun x => lower (A x.1) x.2.val.1 x.2.val.2

def curvature (F : Fin 4 → Fin 4 → Connection.Mat) : CurvatureEntries :=
  WithLp.toLp 2 fun x => lower (F x.1 x.2.1) x.2.2.1 x.2.2.2

theorem lowered_sq {ι : Type*} [Fintype ι] (A : ι → Connection.Mat) :
    ‖lowered A‖^2 = ∑ i, ∑ ab : Pair, (lower (A i) ab.val.1 ab.val.2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem curvature_sq (F : Fin 4 → Fin 4 → Connection.Mat) :
    ‖curvature F‖^2 = ∑ i, ∑ j, ∑ a, ∑ b, (lower (F i j) a b)^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  rfl

section Frame
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Connection.Setting I g t)

theorem connection_entry (p : M) (i : Fin 4) (ab : Pair) :
    lowered (fun j => C.A j p) (i,ab) =
      g p (C.metric.vectorDerivative (C.e ab.val.2) p (C.e i p)) (C.e ab.val.1 p) :=
  C.lower_Aform p _ _ _

theorem curvature_entry (p : M) (i j a b : Fin 4) :
    curvature (fun k l => C.F k l p) (i,j,a,b) =
      C.metric.four p (C.e i p) (C.e j p) (C.e a p) (C.e b p) :=
  (C.four_eq_F i j a b p).symm

end Frame

abbrev leafMeasure (g : Field Mat) := Initial.Continuity.dV g

def leafNorm {E : Type*} [NormedAddCommGroup E] (g : Field Mat) (p : ℝ≥0∞) (u : Field E) :=
  eLpNorm u p (leafMeasure g)

def tensorNorm {r t : ℕ} (g : Field Mat) (p : ℝ≥0∞) (u : Field (AmbientTensor r t)) :=
  leafNorm g p (fun x => Initial.ForcedStrip.Norms.length (g x) (u x))

end Curvature.Elliptic.ReferenceChart
