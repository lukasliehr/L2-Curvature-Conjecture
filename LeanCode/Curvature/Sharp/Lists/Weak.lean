import Curvature.Sharp.Lists.Blocks
import Curvature.Sharp.Lists.Projection
import Curvature.Sharp.Setting.Slices.Value
import Curvature.Sobolev.ComplexTests

/-!
# Real-linear operations on weak slab data

Real test functions allow both complex coordinate projections
and conjugation. The same operations commute with the unique
continuous representative at every time, including the endpoints.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open Sobolev (Gradient gradient_norm_sq)
open Fourier.ProductL2 (slice slice_of_ae)

namespace Energy

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {T : ℝ} (u : Energy T V) (L : V →L[ℝ] W)

attribute [local instance] complete

def post : Energy T W where
  pos := u.pos
  v := L ∘ u.v
  dt := L ∘ u.dt
  dx := fun z => WithLp.toLp 2 fun i => L (u.dx z i)
  v_measurable := L.continuous.comp_stronglyMeasurable u.v_measurable
  dt_measurable := L.continuous.comp_stronglyMeasurable u.dt_measurable
  dx_measurable := by
    have hc : Continuous (fun d : Gradient 2 V =>
        (WithLp.toLp 2 fun i => L (d i) : Gradient 2 W)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        L.continuous.comp (PiLp.continuous_apply 2 _ i))
    exact hc.comp_stronglyMeasurable u.dx_measurable
  v_mem := L.comp_memLp' u.v_mem
  dt_mem := L.comp_memLp' u.dt_mem
  dx_mem := memLp_piLp_iff.mpr fun i => L.comp_memLp' (u.dx_mem.eval_piLp i)
  time_weak := u.time_weak.postcomp L
  space_weak := fun i => (u.space_weak i).postcomp L

theorem post_value {t : ℝ} (ht : t ∈ Icc 0 T) :
    (u.post L).value t = L.compLpL 2 volume (u.value t) := by
  refine (u.post L).value_unique
    ((L.compLpL 2 volume).continuous.comp_continuousOn u.value_continuous) ?_ ht
  filter_upwards [u.value_joint] with t he
  refine (slice_of_ae (v := L.compLpL 2 volume (u.value t)) ?_).symm
  exact ((L.coeFn_compLpL _).trans (he.fun_comp L)).symm

theorem post_gradient_le (hL : ∀ x, ‖L x‖ ≤ ‖x‖) (z : ℝ × X) :
    ‖(u.post L).dx z‖ ≤ ‖u.dx z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [gradient_norm_sq,gradient_norm_sq]
  exact Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (hL _) 2

theorem post_gradient_eq (hL : ∀ x, ‖L x‖ = ‖x‖) (z : ℝ × X) :
    ‖(u.post L).dx z‖ = ‖u.dx z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gradient_norm_sq,gradient_norm_sq]
  exact Finset.sum_congr rfl fun _ _ => congrArg (· ^ 2) (hL _)

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V) (i : ι)

def component := u.post ((coord b i).restrictScalars ℝ)

theorem component_value {t : ℝ} (ht : t ∈ Icc 0 T) :
    (u.component b i).value t = coordinateLp b i (u.value t) := by
  rw [component,post_value _ _ ht]
  apply Lp.ext
  exact (((coord b i).restrictScalars ℝ).coeFn_compLpL _).trans (coordinateLp_apply b i _).symm

def conjugate (w : Energy T ℂ) := w.post Complex.conjCLE.toContinuousLinearMap

theorem conjugate_value (w : Energy T ℂ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w.conjugate.value t = star (w.value t) := by
  rw [conjugate,post_value _ _ ht]
  exact conjugateL2_eq _

end Energy
end Curvature.Sharp
