import Curvature.FIO.CutoffInverse.Correction
import Curvature.FIO.Spectral.Density

/-!
# Identification on bounded frequencies and extension by density

For `sc:fio:actual-inverse`, the flat inverse Fourier transform
and the actual cutoff map differ by the correction operator.
The frequency transform is unitary, so the same square bound
applies after conjugating the target back to frequency space.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO.CutoffInverse
open Branch (Data Sign)
open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Sobolev (pairing l2_norm_sq l2_sq_integrable)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (n : ℕ+)

theorem value_bounded (f : D) (x : X) :
    value d σ n f.val x = d.M σ n f x - Cubes.phase Cubes.flat f x := by
  rw [(representation d σ n f.val x).2,d.M_apply,Cubes.phase,← smul_sub,
    ← integral_sub (Cubes.phase_integrable (Φ := d.Φ σ n) (d.measurable_Φ σ n) f x)
      (Cubes.phase_integrable Cubes.flat_measurable f x)]
  simp only [kernel,sub_mul,mul_assoc,integral_const_mul,Complex.real_smul]

variable (M : Scalar →L[ℂ] Scalar) (hM : ∀ f : D, ⇑(M f.val) =ᵐ[volume] d.M σ n f)
include hM

theorem on_bounded (f : D) :
    M f.val - frequency.symm f.val = operator d σ n f.val := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (M f.val) (frequency.symm f.val),hM f,Cubes.flat_ae f,
    operator_ae d σ n f.val] with x he hh hf hu
  rw [he,Pi.sub_apply,hh,hf,hu,value_bounded]

theorem identification (f : Scalar) :
    M f - frequency.symm f = operator d σ n f := by
  have he : (fun z => M z - frequency.symm z) = operator d σ n := by
    refine Spectral.entry_dense.equalizer (M.continuous.sub frequency.symm.continuous)
      (operator d σ n).continuous ?_
    funext u
    exact on_bounded d σ n M hM (Initial.Bounds.tests u)
  exact congrFun he f

theorem sum_bound {ι : Type*} (s : Finset ι) {u : ι → Scalar} (hu : Orthonormal ℂ u) :
    ∑ j ∈ s, ‖frequency (M (u j)) - u j‖^2 ≤ cost d n := by
  refine le_trans (le_of_eq ?_) (orthonormal_sum d σ n s hu)
  refine Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
  rw [← identification d σ n M hM,← frequency.norm_map (M (u j) - frequency.symm (u j)),
    map_sub,frequency.apply_symm_apply]

end Curvature.FIO.CutoffInverse
