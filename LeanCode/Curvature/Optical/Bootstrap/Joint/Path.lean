import Curvature.Optical.Bootstrap.Joint.Path.Output
import Curvature.Optical.Bootstrap.Joint.Path.Besov

/-!
# Linear combinations of estimated primitive paths

Steps 2–4 of `st:fd112-2:mass`. Each estimate keeps the actual
integrable rays and the same continuous path as the Fourier bound.
All operations below use the original constants and the extended
nonnegative arithmetic, even for zero coefficients.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Estimate

open Sharp (X Cutoff slab time primitive)
open Planar.Bands (realFourier realFourier_congr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℝ} {C : Cutoff} {u v : PlaneEvent → E} {B D : ℝ≥0∞}

theorem path (hu : Estimate C s u B) : Path s (primitive s u) := output_path' hu.output

theorem mono (hu : Estimate C s u B) (h : B ≤ D) : Estimate C s u D :=
  ⟨hu.output,hu.bound.trans h⟩

theorem congr_ae (hu : Estimate C s u B) (h : u =ᵐ[slab s] v) :
    Estimate C s v B :=
  ⟨hu.output.congr h,(realFourier_congr C ⊤ (bulk_of_rays (Sharp.primitive_congr h))).symm.trans_le
    hu.bound⟩

theorem add (hu : Estimate C s u B) (hv : Estimate C s v D) :
    Estimate C s (u+v) (B+D) :=
  ⟨output_add hu.output hv.output,
    (realFourier_congr C ⊤ (output_primitive_add_ae hu.output hv.output)).trans_le
      ((hu.path.besov_add C hv.path).trans (add_le_add hu.bound hv.bound))⟩

theorem sub (hu : Estimate C s u B) (hv : Estimate C s v D) :
    Estimate C s (u-v) (B+D) :=
  ⟨output_sub hu.output hv.output,
    (realFourier_congr C ⊤ (output_primitive_sub_ae hu.output hv.output)).trans_le
      ((hu.path.besov_sub C hv.path).trans (add_le_add hu.bound hv.bound))⟩

theorem neg (hu : Estimate C s u B) : Estimate C s (-u) B :=
  ⟨output_neg hu.output,
    (realFourier_congr C ⊤ (output_primitive_neg_ae hu.output)).trans_le
      ((hu.path.besov_neg C).trans_le hu.bound)⟩

theorem smul (hu : Estimate C s u B) (a : ℝ) :
    Estimate C s (a • u) (ENNReal.ofReal |a| * B) :=
  ⟨output_smul hu.output a,
    (realFourier_congr C ⊤ (output_primitive_smul_ae hu.output a)).trans_le
      ((hu.path.besov_smul C a).trans_le (mul_le_mul_right hu.bound _))⟩

end Curvature.Optical.Bootstrap.Joint.Estimate
