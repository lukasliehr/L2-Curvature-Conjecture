import Curvature.Optical.Bootstrap.WeakRay.Cutoff.Profile
import Curvature.Optical.Massive.FaceTraces.Tensor
import Curvature.Optical.Massive.Multiplier.Real
import Curvature.Measure.Mollifier.Product

/-!
# Multiplication by a fixed spatial profile on the real slab

For `st:fd112-2:weak-ray` the bulk product rule uses the supremum
of the profile and its gradient. At the initial cap the multiplied
trace agrees with the product of the original trace and the same
profile. The spatial L² bound for its gradient then gives the
half-order bound without any lower bound for the slab length.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay.Profile

open Sharp (X RealEnergy Cutoff slab)
open Sharp.Frame (multiply multiply_ae)
open Sharp.Euclidean (energy realSize)
open Sobolev (L2Class Gradient axis HasWeakGradient classicalGradient classicalGradient_continuous)
open Massive.FaceTraces (simple simple_norm)
open Massive.Multiplier (cost cost_pos half_real)
open Fourier.ProductL2 (slice_of_ae)

variable {s K : ℝ} {m : X → ℝ} (h : Profile m K) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def cut (m : X → ℝ) (v : ℝ × X → E) (z : ℝ × X) := m z.2 • v z

def row (m : X → ℝ) (v : ℝ × X → E) (z : ℝ × X) : Gradient 2 E :=
  simple (v z) (classicalGradient m z.2)

include h

theorem cut_meas {v : ℝ × X → E} (hv : StronglyMeasurable v) : StronglyMeasurable (cut m v) :=
  (h.smooth.continuous.comp continuous_snd).stronglyMeasurable.smul hv

theorem row_meas {v : ℝ × X → E} (hv : StronglyMeasurable v) : StronglyMeasurable (row m v) := by
  have hc : Continuous (fun z : E × X => simple z.1 z.2) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd).smul continuous_fst)
  have hg := classicalGradient_continuous (h.smooth.of_le (by simp))
  exact hc.comp_stronglyMeasurable (hv.prodMk (hg.comp continuous_snd).stronglyMeasurable)

theorem cut_bound (v : ℝ × X → E) :
    eLpNorm (cut m v) 2 (slab s) ≤ ENNReal.ofReal K * eLpNorm v 2 (slab s) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => ?_) 2
  rw [cut,norm_smul]
  exact mul_le_mul_of_nonneg_right (h.value _) (norm_nonneg _)

theorem row_bound (v : ℝ × X → E) :
    eLpNorm (row m v) 2 (slab s) ≤ ENNReal.ofReal K * eLpNorm v 2 (slab s) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => ?_) 2
  rw [row,simple_norm]
  exact mul_le_mul_of_nonneg_right (h.derivative _) (norm_nonneg _)

theorem cut_mem {v : ℝ × X → E} (hv : StronglyMeasurable v) (hm : MemLp v 2 (slab s)) :
    MemLp (cut m v) 2 (slab s) :=
  ⟨(h.cut_meas hv).aestronglyMeasurable,
    (h.cut_bound v).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)⟩

theorem row_mem {v : ℝ × X → E} (hv : StronglyMeasurable v) (hm : MemLp v 2 (slab s)) :
    MemLp (row m v) 2 (slab s) :=
  ⟨(h.row_meas hv).aestronglyMeasurable,
    (h.row_bound v).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)⟩

theorem direction (z v : ℝ × X) :
    fderiv ℝ (m ∘ Prod.snd) z v = fderiv ℝ m z.2 v.2 := by
  rw [fderiv_comp _ (h.smooth.differentiable (by simp) _) differentiableAt_snd,fderiv_snd]
  rfl

def localize (h : Profile m K) (u : RealEnergy s E) : RealEnergy s E where
  pos := u.pos
  v := cut m u.v
  dt := cut m u.dt
  dx := cut m u.dx + row m u.v
  v_measurable := h.cut_meas u.v_measurable
  dt_measurable := h.cut_meas u.dt_measurable
  dx_measurable := (h.cut_meas u.dx_measurable).add (h.row_meas u.v_measurable)
  v_mem := h.cut_mem u.v_measurable u.v_mem
  dt_mem := h.cut_mem u.dt_measurable u.dt_mem
  dx_mem := (h.cut_mem u.dx_measurable u.dx_mem).add (h.row_mem u.v_measurable u.v_mem)
  time_weak := by
    have hh := u.time_weak.mul_cutoff (η := m ∘ Prod.snd) (h.smooth.comp contDiff_snd).contDiffOn
    refine hh.congr .rfl (.of_forall fun z => ?_)
    simp only [h.direction]
    simp [cut]
  space_weak := by
    intro i
    have hh := (u.space_weak i).mul_cutoff (η := m ∘ Prod.snd)
      (h.smooth.comp contDiff_snd).contDiffOn
    refine hh.congr .rfl (.of_forall fun z => ?_)
    simp only [h.direction]
    rfl

theorem top : eLpNorm m ⊤ volume ≤ ENNReal.ofReal K :=
  eLpNormEssSup_le_of_ae_bound (.of_forall h.value)

theorem mem : MemLp m ⊤ volume :=
  ⟨h.smooth.continuous.aestronglyMeasurable,h.top.trans_lt ENNReal.ofReal_lt_top⟩

theorem gradient_mem : MemLp (classicalGradient m) 2 volume :=
  ⟨(classicalGradient_continuous (h.smooth.of_le (by simp))).aestronglyMeasurable,
    h.bulk.trans_lt ENNReal.ofReal_lt_top⟩

theorem gradient_weak : HasWeakGradient ⊤ m (classicalGradient m) := by
  have hc : ContDiffOn ℝ 1 m (⊤ : TopologicalSpace.Opens X) :=
    (h.smooth.of_le (by simp)).contDiffOn
  exact ⟨(Sobolev.hasWeakDeriv_of_contDiffOn hc (axis 0)).source,
    fun i => Sobolev.hasWeakDeriv_of_contDiffOn hc (axis i)⟩

variable [FiniteDimensional ℝ E] (u : RealEnergy s E)

theorem value_eq {t : ℝ} (ht : t ∈ Icc 0 s) :
    (h.localize u).value t = multiply h.mem (u.value t) := by
  refine (h.localize u).value_unique
    ((multiply h.mem).continuous.comp_continuousOn u.value_continuous) ?_ ht
  filter_upwards [u.value_joint] with t he
  refine (slice_of_ae (v := multiply h.mem (u.value t)) ?_).symm
  filter_upwards [multiply_ae h.mem (u.value t),he] with y hy hv
  exact (hy.trans (congrArg (m y • ·) hv)).symm

theorem initial (C : Cutoff) :
    realSize (1/2) ((h.localize u).value 0) ≤
      ENNReal.ofReal cost * (ENNReal.ofReal K + ENNReal.ofReal K) * realSize (1/2) (u.value 0) := by
  rw [h.value_eq u (left_mem_Icc.mpr u.pos.le)]
  exact (half_real C h.mem h.gradient_mem h.gradient_weak (multiply_ae h.mem _)).trans
    (mul_le_mul_left (mul_le_mul_right (add_le_add h.top h.bulk) _) _)

end Curvature.Optical.Bootstrap.WeakRay.Profile
