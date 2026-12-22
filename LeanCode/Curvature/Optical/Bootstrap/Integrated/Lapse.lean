import Curvature.Optical.Bootstrap.Low
import Curvature.Measure.Mollifier.Product

/-!
# Smooth coefficients and the multiplier norm

Use the spatial weak product rule with the actual lapse on each
slice. The value needs only the bulk L² estimate and a finite ray
bound. No time derivatives of a coefficient enter the multiplier norm.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab Q majorant primitive)
open Sharp.Euclidean (M M_eq SliceGradient energy)
open Sharp.Frame (SlabField Smooth Slab)
open Sobolev (L2Class Gradient HasWeakDeriv HasWeakGradient classicalGradient axis)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {s h η K₀ : ℝ} {C : Cutoff} {p : Profiles}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Integrated

def entry (w : X) (v : V) : Gradient 2 V := WithLp.toLp 2 fun i => w i • v

theorem entry_norm (w : X) (v : V) : ‖entry w v‖ = ‖w‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Sobolev.gradient_norm_sq,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (congrArg (· ^ (2:ℕ)) (norm_smul (w i) v)).trans
    (mul_pow _ _ 2)

theorem entry_continuous : Continuous (fun z : X × V => entry z.1 z.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    ((PiLp.continuous_apply 2 _ i).comp continuous_fst).smul continuous_snd)

def dnCost (K₀ : ℝ) := 2 * √K₀ * K₀

end Integrated

namespace SmallFace

open Integrated (entry entry_norm entry_continuous dnCost)

variable (A : SmallFace C p K₀ h η s)

def spatialLapse (z : PlaneEvent) :=
  classicalGradient (fun x => A.setting.n (z.1,x)) z.2

theorem dn_measurable : AEStronglyMeasurable A.spatialLapse (slab s) := by
  have hd := (Slab.spatial (f := fun t x => A.setting.n (t,x)) A.duration
    A.setting.n_smooth).continuousOn
  have hc : ContinuousOn A.spatialLapse (Planar.strip s) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun _ => hd.clm_apply continuousOn_const)
  rw [Sharp.slab_closed]
  exact hc.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

theorem dn_le {z : PlaneEvent} (hz : z ∈ Planar.strip s) :
    ‖A.spatialLapse z‖ ≤ dnCost K₀ := by
  have hp := zero_lt_one.trans_le A.input.one
  exact (A.dn_coordinate ⟨z.1,hz.1⟩ z.2).trans (mul_le_mul_of_nonneg_left
    ((A.dn_point hz).trans (mul_le_of_le_one_right hp.le A.input.size.2)) (by positivity))

theorem n_le {z : PlaneEvent} (hz : z ∈ Planar.strip s) : ‖A.setting.n z‖ ≤ 1 := by
  have hh := A.lapse_value hz
  rw [Real.norm_of_nonneg (by linarith only [hh.1] : 0 ≤ A.setting.n z)]
  exact hh.2

theorem ray_smul (f : PlaneEvent → V) :
    Q s (fun z => A.setting.n z • f z) ≤ Q s f := by
  unfold Q xt
  refine eLpNorm_mono_enorm fun x => ?_
  rw [enorm_eq_self,enorm_eq_self]
  refine eLpNorm_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (A.n_le (ClosedData.mem ht))

theorem n_joint : AEStronglyMeasurable A.setting.n (slab s) := by
  rw [Sharp.slab_closed]
  exact A.setting.n_smooth.continuousOn.aestronglyMeasurable
    (measurableSet_Icc.prod MeasurableSet.univ)

variable {f : PlaneEvent → V} {g : PlaneEvent → Gradient 2 V}

theorem derivative_product (hf : MemLp f 2 (slab s)) (hg : SliceGradient s f g) :
    ∃ G, SliceGradient s (fun z => A.setting.n z • f z) G ∧
      eLpNorm G 2 (slab s) ≤ eLpNorm g 2 (slab s) +
        ENNReal.ofReal (dnCost K₀) * eLpNorm f 2 (slab s) := by
  let G (z : PlaneEvent) := A.setting.n z • g z
  let H (z : PlaneEvent) := entry (A.spatialLapse z) (f z)
  have hG : AEStronglyMeasurable G (slab s) := A.n_joint.smul hg.mem.1
  have hH : AEStronglyMeasurable H (slab s) :=
    entry_continuous.comp_aestronglyMeasurable (A.dn_measurable.prodMk hf.1)
  have hb : eLpNorm G 2 (slab s) ≤ eLpNorm g 2 (slab s) := by
    refine eLpNorm_mono_ae ((RaySup.mem_strip s).mono fun z hz => ?_)
    unfold G
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (A.n_le hz)
  have hc : eLpNorm H 2 (slab s) ≤ ENNReal.ofReal (dnCost K₀) * eLpNorm f 2 (slab s) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((RaySup.mem_strip s).mono fun z hz => ?_) _
    exact (entry_norm _ _).trans_le (mul_le_mul_of_nonneg_right (A.dn_le hz) (norm_nonneg _))
  have hh := (eLpNorm_add_le hG hH (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add hb hc)
  refine ⟨G+H,⟨⟨hG.add hH,hh.trans_lt (ENNReal.add_lt_top.mpr
    ⟨hg.mem.2,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2⟩)⟩,?_⟩,hh⟩
  filter_upwards [hg.weak,ae_restrict_mem measurableSet_Icc] with t ht ht'
  have hi (i : Fin 2) := (ht.2 i).mul_cutoff (A.n_smooth ⟨t,ht'⟩).contDiffOn
  exact ⟨(hi 0).source,hi⟩

end SmallFace
end Curvature.Optical.Bootstrap
