import Curvature.Optical.Bootstrap.GraphSource.Bulk
import Curvature.Optical.Massive.FaceTraces.Inputs.Four
import Curvature.Optical.Massive.Commutator.Parallel

/-!
# Continuous quartic traces of the lower-order fields

For `st:fd113-1:graph-source`, use the continuous half-order path
of the energy class, retaining agreement with the smooth lists at
all times. The fourth norm of K includes the lapse on each leaf.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open Sharp.PlaneSobolev (real_four half_range C_pos)
open Massive
open Massive.FaceTraces

local instance : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
open Sharp.Euclidean (energy)
open Sharp.Frame (Smooth SlabField)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem four_mem (u : Hs.realSpace (1/2) 2 E) :
    MemLp (Hs.realPhysical half_range.1.le u) 4 volume :=
  ⟨(Lp.memLp _).1,(real_four u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)⟩

def lift₄ (u : Hs.realSpace (1/2) 2 E) := (four_mem u).toLp _

theorem lift₄_sub (u v : Hs.realSpace (1/2) 2 E) : lift₄ (u-v) = lift₄ u - lift₄ v := by
  apply Lp.ext
  refine (four_mem _).coeFn_toLp.trans ?_
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans (((four_mem u).coeFn_toLp.symm.sub
    (four_mem v).coeFn_toLp.symm).trans (Lp.coeFn_sub _ _).symm)

theorem lift₄_le (u : Hs.realSpace (1/2) 2 E) :
    ‖lift₄ u‖ ≤ Sharp.PlaneSobolev.C (1/2) * ‖u‖ := by
  have hc := C_pos half_range
  have h := real_four u
  rw [← ofReal_norm,← ENNReal.ofReal_mul hc.le] at h
  rw [lift₄,Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

theorem lift₄_continuous : Continuous (lift₄ (E := E)) := by
  refine continuous_iff_continuousAt.mpr fun u => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h := ((show Tendsto id (𝓝 u) (𝓝 u) from tendsto_id).sub_const u).norm.const_mul (Sharp.PlaneSobolev.C (1/2))
  rw [sub_self,norm_zero,mul_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) h
  rw [← lift₄_sub]
  exact lift₄_le _

def Quartic (s : ℝ) (u : PlaneEvent → E) (B : ℝ) : Prop :=
  ∃ v : Time s → Lp E 4 (volume : Measure X), Continuous v ∧
    ∀ t, ⇑(v t) =ᵐ[volume] (fun x => u (t,x)) ∧ ‖v t‖ ≤ B

theorem quartic {u : PlaneEvent → E} {B : ℝ} (hB : 0 ≤ B)
    (hu : ContinuousOn u (Planar.strip s)) (he : energy s u ≤ ENNReal.ofReal B) (χ : Cutoff)
    (hs : 0 < s) : Quartic s u (Sharp.PlaneSobolev.C (1/2) * (Inputs.cost * B)) := by
  obtain ⟨d⟩ := (EnergySpace.components_iff hs).mp ((Sharp.Euclidean.energy_finite_iff _).mp
    (he.trans_lt ENNReal.ofReal_lt_top))
  obtain ⟨z,hz,hz'⟩ := Inputs.path χ hs d hB he
  refine ⟨_,lift₄_continuous.comp hz,fun t => ⟨?_,(lift₄_le (z t)).trans
    (mul_le_mul_of_nonneg_left (hz' t).2 (C_pos half_range).le)⟩⟩
  refine (four_mem (z t)).coeFn_toLp.trans ?_
  rw [(hz' t).1]
  exact d.value.classical hs hu t.property

theorem K_bound (t : Time s) :
    eLpNorm (fun x => A.setting.list A.setting.K (t,x)) 4 volume ≤
      ENNReal.ofReal (Inputs.cost * (Low.flat K₀ 2 * η)) := by
  have hf := Massive.Commutator.list_smooth A.setting (CutTrace.chi_smooth A.setting)
  obtain ⟨d⟩ := (EnergySpace.components_iff A.duration).mp ((Sharp.Euclidean.energy_finite_iff _).mp
    (A.chi_flat.trans_lt ENNReal.ofReal_lt_top))
  obtain ⟨_,_,_,hz⟩ := d.half_trace A.duration C
  have hu := (hz t t.property).2
  rw [eLpNorm_congr_ae (d.value.classical A.duration hf.continuousOn t.property)] at hu
  have hc := zero_le_one.trans Inputs.cost_one
  rw [ENNReal.ofReal_mul hc]
  refine (eLpNorm_mono fun x => ?_).trans ((le_add_self.trans hu).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal Inputs.cost_le) A.chi_flat))
  have he : A.setting.K (t,x) = A.setting.n (t,x) • A.setting.χ (t,x) := rfl
  have hn := A.B.lapse _ (A.setting.mem (ClosedData.mem (p := (t.val,x)) t.property)).1
  simp only [Hodge.Setting.list,he,map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((abs_of_nonneg (show 0 ≤ A.setting.n (t,x) from le_trans (by norm_num : (0:ℝ) ≤ 1/2) hn.1)).trans_le hn.2)

end Curvature.Optical.Bootstrap.GraphSource
