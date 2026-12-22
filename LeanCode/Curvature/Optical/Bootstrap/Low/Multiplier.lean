import Curvature.Optical.Bootstrap.Low.Lapse

/-!
# Multiplication by the lapse in the bulk block sum

Take the actual spatial differentials in the graph labels and apply
the scalar multiplier estimate to full real component lists. The
constant is independent of the face and the time representative.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.SmallFace

open Sharp (X Cutoff xt time slab)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Massive (Family Projection Ambient Admissible Xq)
open Sobolev (classicalGradient Gradient HasWeakGradient axis hasWeakDeriv_of_contDiffOn)
open Fourier.ProductL2 (slice)

variable {K₀ η s h : ℝ} {p : Profiles} {C : Cutoff} (A : SmallFace C p K₀ h η s)

def coeffBound (K₀ : ℝ) := 1 + 2*K₀^2

theorem n_mem (t : Time s) : MemLp (A.n t) ⊤ volume :=
  ⟨(A.n_smooth t).continuous.aestronglyMeasurable,(A.n_norm t).trans_lt (by simp)⟩

theorem dn_mem (t : Time s) : MemLp (A.dn t) 2 volume := by
  refine ⟨Continuous.aestronglyMeasurable ?_,(A.dn_norm t).trans_lt ENNReal.ofReal_lt_top⟩
  have hh := (A.n_smooth t).continuous_fderiv (by simp)
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => hh.clm_apply (continuous_const (y := axis i)))

theorem dn_weak (t : Time s) : HasWeakGradient ⊤ (A.n t) (A.dn t) := by
  have hs : ContDiffOn ℝ 1 (A.n t) (⊤ : TopologicalSpace.Opens X) :=
    ((A.n_smooth t).of_le (by simp)).contDiffOn
  exact ⟨(hasWeakDeriv_of_contDiffOn hs (axis 0)).source,
    fun j => hasWeakDeriv_of_contDiffOn hs (axis j)⟩

theorem n_size (t : Time s) :
    Massive.Multiplier.size (A.n t) (A.dn t) ≤ ENNReal.ofReal (coeffBound K₀) := by
  rw [Massive.Multiplier.size,coeffBound,ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one]
  exact add_le_add (A.n_norm t) ((A.dn_norm t).trans
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) A.input.size.2)))

theorem lapse_product {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : Time s × X → V) :
    Xq C .two (fun z => A.n z.1 z.2 • f z) ≤
      ENNReal.ofReal Massive.Multiplier.cost * ENNReal.ofReal (coeffBound K₀) * Xq C .two f := by
  by_cases hu : Xq C .two f = ⊤
  · rw [hu,ENNReal.mul_top]
    · exact le_top
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr Massive.Multiplier.cost_pos).ne'
      (ENNReal.ofReal_pos.mpr (by unfold coeffBound; positivity)).ne'
  have hf := Massive.Xq_admissible C hu
  have hm : Continuous (fun z : Time s × X => A.n z.1 z.2) :=
    A.setting.n_smooth.continuousOn.comp_continuous
      (f := fun z : Time s × X => (z.1.val,z.2))
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ClosedData.mem z.1.property)
  let L := ContinuousLinearMap.id ℝ V
  have he := Massive.Arrays.bulk_map_Xq C L hm.aestronglyMeasurable A.n_mem
    hf.joint hf.required A.dn_mem A.dn_weak A.n_size
  have hi : ‖L‖ₑ ≤ 1 := by
    rw [← ofReal_norm,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le
  exact he.trans (mul_le_mul_left (mul_le_mul_left (mul_le_of_le_one_right zero_le hi) _) _)

end Curvature.Optical.Bootstrap.SmallFace
