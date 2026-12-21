import Curvature.Atoms.Setting.Fields
import Curvature.Connection.Entries.Acceleration
import Curvature.Connection.Entries.Splitting

/-!
# The deformation tensor of the time normal

Lemma 105.3 (`st:bobo6:deformation`). The smooth extended-frame calculus
applies at temporal boundary points as well as interior points.
-/

open Module
open scoped Manifold ContDiff
noncomputable section

namespace Curvature.Atoms
open Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem deformation_spatial (p : M) (i k : Fin 3) :
    deformation C p (C.e i.succ p) (C.e k.succ p) = -2 * C.k i k p := by
  have he (u v : Fin 3) : g p (C.metric.vectorDerivative (normal I g t) p
      (C.e u.succ p)) (C.e v.succ p) = -C.k u v p := by
    rw [Setting.k, Setting.second, SmoothMetric.secondForm, neg_neg]
  rw [deformation_apply, he, he, C.k_symm k i p]
  ring

theorem deformation_time (p : M) (i : Fin 3) :
    deformation C p (C.e 0 p) (C.e i.succ p) = (lapse I g t p)⁻¹ * C.d (lapse I g t) p i ∧
    deformation C p (C.e i.succ p) (C.e 0 p) = (lapse I g t p)⁻¹ * C.d (lapse I g t) p i := by
  rw [deformation_symm C p (C.e i.succ p), and_self, deformation_apply,
    C.e_zero, C.derivative_normal, add_zero]
  exact (C.acceleration_log i p).trans (C.lapse_smooth.log_deriv p (lapse_pos (C.timelike p)) _)

theorem deformation_zero (p : M) : deformation C p (C.e 0 p) (C.e 0 p) = 0 := by
  rw [deformation_apply, C.e_zero, C.derivative_normal, zero_add]

end Curvature.Atoms
