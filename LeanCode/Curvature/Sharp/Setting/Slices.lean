import Curvature.Sharp.Setting.Slices.Classes
import Curvature.Sharp.Setting.Slices.Space
import Curvature.Fourier.TimeSlices

/-!
# Initial trace and the actual slab energy

Step 3 of Definition 23.1 (`st:sharp-a:setting`). Both endpoint
values are those of the unique continuous representative. The
initial H¹ᐟ² norm is retained as a separate term of the energy.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Fourier.ProductL2 (slice slice_mem coe_slice)
open Fourier.TimeSlices (window length WeakTime Represents)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Energy
variable {T : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (u : Energy T F)

attribute [local instance] complete sepE sep


theorem derivative_unique {dt : ℝ × X → F} {dx : ℝ × X → Gradient 2 F}
    (ht : HasWeakDeriv volume (openSlab T) [(1,0)] u.v dt)
    (hx : ∀ i, HasWeakDeriv volume (openSlab T) [(0,axis i)] u.v (fun z => dx z i)) :
    u.dt =ᵐ[slab T] dt ∧ u.dx =ᵐ[slab T] dx := by
  rw [slab_open]
  refine ⟨u.time_weak.unique ht,?_⟩
  filter_upwards [ae_all_iff.mpr fun i => (u.space_weak i).unique (hx i)] with z hz
  exact PiLp.ext hz

theorem value_weak : WeakTime 0 T u.value (slice volume u.dt) := by
  intro φ
  refine Eq.trans (integral_congr_ae ?_) (u.weak_time φ)
  exact u.represents.ae.mono fun r hr => congrArg (deriv φ r • ·) hr

theorem initial_exists :
    ∃ z : H (1/2) F, Hs.physical (by norm_num) z = u.value 0 ∧
      ‖z‖^2 ≤ T⁻¹ * (eLpNorm u.space 2 (time T)).toReal^2 +
        2 * (eLpNorm u.space 2 (time T)).toReal * (eLpNorm u.dt 2 (slab T)).toReal := by
  obtain ⟨hw,he⟩ := Fourier.ProductL2.mem_slice u.dt_measurable u.dt_mem
  have hs := u.space_mem
  have hv := u.space_value
  rw [slab,← he,time_open]
  rw [time_open] at hw hs hv
  exact Fourier.TimeSlices.slab_initial u.pos u.value_continuous hs hw hv u.value_weak

def initial : H (1/2) F := u.initial_exists.choose

theorem initial_eq : Hs.physical (by norm_num) u.initial = u.value 0 :=
  u.initial_exists.choose_spec.1

theorem initial_bound :
    ‖u.initial‖^2 ≤ T⁻¹ * (eLpNorm u.space 2 (time T)).toReal^2 +
      2 * (eLpNorm u.space 2 (time T)).toReal * (eLpNorm u.dt 2 (slab T)).toReal :=
  u.initial_exists.choose_spec.2

def E : ℝ :=
  (eLpNorm u.dt 2 (slab T)).toReal + (eLpNorm u.dx 2 (slab T)).toReal +
    (eLpNorm u.v 2 (slab T)).toReal + ‖u.initial‖

theorem E_nonneg : 0 ≤ u.E := by unfold Energy.E; positivity

theorem E_enorm : ENNReal.ofReal u.E =
    eLpNorm u.dt 2 (slab T) + eLpNorm u.dx 2 (slab T) + eLpNorm u.v 2 (slab T) +
      ‖u.initial‖ₑ := by
  unfold Energy.E
  rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _),ofReal_norm,
    ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal u.dt_mem.2.ne,ENNReal.ofReal_toReal u.dx_mem.2.ne,
    ENNReal.ofReal_toReal u.v_mem.2.ne]

end Energy
end Curvature.Sharp
