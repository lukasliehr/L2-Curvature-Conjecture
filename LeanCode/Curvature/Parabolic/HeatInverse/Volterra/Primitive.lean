import Curvature.Parabolic.EnergySpace.Basic

/-!
# Square-integrable forcing and continuous paths

For `sc:parabolic:heat-inverse`, primitives of the open-interval
classes give continuous paths up to both endpoints. Conversely a
continuous path on the compact interval represents a square-integrable
class on the open interval by clamped extension.
-/

open Set Filter MeasureTheory
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Parabolic.Energy

variable {T : ℝ} {X : Type*} [NormedAddCommGroup X]

theorem path_memLp (hT : 0 < T) (u : C(Times T,X)) :
    MemLp (CurveIntegral.extend hT.le u) 2 (μ T) :=
  MemLp.of_bound (CurveIntegral.continuous_extend hT.le u).aestronglyMeasurable
    ‖u‖ (.of_forall fun _ => u.norm_coe_le_norm _)

def pathClass (hT : 0 < T) (u : C(Times T,X)) : Square T X :=
  (path_memLp hT u).toLp _

theorem pathClass_ae (hT : 0 < T) (u : C(Times T,X)) :
    ⇑(pathClass hT u) =ᵐ[μ T] CurveIntegral.extend hT.le u :=
  (path_memLp hT u).coeFn_toLp

theorem pathClass_value (hT : 0 < T) (u : C(Times T,X)) :
    ∀ᵐ r ∂μ T, ∀ hr : r ∈ Icc 0 T, pathClass hT u r = u ⟨r,hr⟩ := by
  filter_upwards [pathClass_ae hT u] with r hr hs
  exact hr.trans (CurveIntegral.extend_coe hT.le u ⟨r,hs⟩)

variable [NormedSpace ℝ X]

theorem primitive_continuous (hT : 0 < T) (v : Square T X) :
    Continuous (primitive v) := by
  have hh : IntegrableOn v (uIcc 0 T) := by
    rw [uIcc_of_le hT.le,IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact integrable v
  have hc := intervalIntegral.continuousOn_primitive_interval hh
  rw [uIcc_of_le hT.le] at hc
  rw [show primitive v = (Icc (0:ℝ) T).restrict (fun t => ∫ r in (0:ℝ)..t, v r) from
    funext (primitive_eq v)]
  exact hc.restrict

theorem primitive_sub (v w : Square T X) (t : Times T) :
    primitive (v-w) t = primitive v t - primitive w t := by
  rw [primitive,primitive,primitive,← integral_sub ((integrable v).mono_measure (measure_le t))
    ((integrable w).mono_measure (measure_le t))]
  exact integral_congr_ae ((Lp.coeFn_sub v w).filter_mono (ae_mono (measure_le t)))

theorem primitive_start (hT : 0 < T) (v : Square T X) :
    primitive v (start hT) = 0 := by
  rw [primitive_eq]
  exact intervalIntegral.integral_same

theorem primitive_fixed [CompleteSpace X] (P : X →L[ℝ] X) (v : Square T X)
    (hv : ∀ᵐ r ∂μ T, P (v r) = v r) (t : Times T) :
    P (primitive v t) = primitive v t := by
  rw [primitive,← P.integral_comp_comm ((integrable v).mono_measure (measure_le t))]
  exact integral_congr_ae (hv.filter_mono (ae_mono (measure_le t)))

end Curvature.Parabolic.Energy
