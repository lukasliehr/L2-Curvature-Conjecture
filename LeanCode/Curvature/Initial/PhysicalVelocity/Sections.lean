import Curvature.Initial.PhysicalVelocity.Kernel

/-!
# L² estimates for all spectral sections

For `st:physical-metric:word-transfer:estimate`, the L⁶ value
of the homogeneous class is the same representative as the
scalar integral. Hölder with the common L³ weight supplies the
third bound. No restriction on the width of the annulus enters.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign Dstar p δ)
open Differentiate (T)
open FIO.Coercivity (AnnularBound)
open Sobolev (S₃ S₃_pos)

variable {v : Seed} {A : ℝ} (hm : AnnularBound v one A) (ha : 0 ≤ A)

include hm ha

theorem scalar_section (f : Dstar) {E : Set Space} (hE : MeasurableSet E) :
    eLpNorm (T v one (cut f hE).val) 2 volume ≤ ENNReal.ofReal (A * ‖f.val‖) := by
  obtain ⟨u,he,h,_⟩ := hm (cut f hE)
  rw [← eLpNorm_congr_ae he,← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_left (cut_norm f hE) ha))

theorem scalar_six (f : Dstar) {E : Set Space} (hE : MeasurableSet E) :
    MemLp (T v one (cut f hE).val) 6 volume ∧
    eLpNorm (T v one (cut f hE).val) 6 volume ≤
      ENNReal.ofReal (S₃ * (A * ‖(Inversion.radius f).val‖)) := by
  obtain ⟨u,he,_,h⟩ := hm (cut f hE)
  obtain ⟨hv,hi⟩ := Inversion.Classes.energy_value he
  refine ⟨hi,?_⟩
  have hs := S₃_pos
  rw [ENNReal.le_ofReal_iff_toReal_le hi.2.ne (by positivity),← eLpNorm_congr_ae hv]
  exact (Inversion.Classes.energy u).value_bound.trans
    (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left (cut_weighted f hE) ha)) S₃_pos.le)

theorem scalar_bound (hv : Measurable v) (f : Dstar) :
    KernelBound (kernel v f) (A * ‖f.val‖) := by
  refine ⟨kernel_measurable hv f,kernel_integrable hv f,fun E hE => ?_⟩
  simp_rw [kernel_section v f hE]
  exact scalar_section hm ha f hE

omit hm ha
variable {g h : Field} {u : Seed} {σ : Sign} (D : Input g h u)
  (hM : AnnularBound (p u σ) one A)

include D hM ha

theorem weighted_bound (f : Dstar) : KernelBound (weighted (p u σ) f g h)
    ((8 * d g h) * (S₃ * (A * ‖(Inversion.radius f).val‖))) := by
  have hv := (Inversion.p_smooth D.data σ).continuous.measurable
  refine ⟨(Complex.measurable_ofReal.comp (D.weight_measurable.comp measurable_fst)).mul
    (kernel_measurable hv f),fun x => (kernel_integrable hv f x).const_mul _,?_⟩
  intro E hE
  simp_rw [weighted_section σ f hE]
  obtain ⟨hi,hh⟩ := scalar_six hM ha f hE
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2)
    hi.aestronglyMeasurable D.weight_measurable.aestronglyMeasurable).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (d_nonneg _ _)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat,D.size]
  exact (mul_le_mul_left D.weight_lp _).trans (mul_le_mul_right hh _)

end Curvature.Initial.PhysicalVelocity
