import Curvature.Optical.Bootstrap.GraphSource.QBulk
import Curvature.Optical.Bootstrap.GraphSource.Product.Basic
import Curvature.Optical.Massive.Graph.Perturbation.ZeroOrder

/-!
# The two factors of the fixed-input variation

For step 2 of `st:fd113-1:graph-pair` we retain the actual fourth
norm of the input. The torsion path has a quantitative bulk bound
and only a qualitative bound on the compact time interval.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair.Variation

open Sharp (X Cutoff)
open Massive (W₁)
open Massive.Correction.Bilinear (One Two read_list read_apply)
open Sobolev (L2Class Hs Gradient)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Sharp.PlaneSobolev (C_pos half_range)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

local instance : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

abbrev Fourth (E : Type*) [NormedAddCommGroup E] := Lp E 4 (volume : Measure X)

theorem input_mem (u : Hs 1 2 W₁) : MemLp (Hs.physical zero_le_one u) 4 volume :=
  ⟨(Lp.memLp _).1,(Massive.Graph.Perturbation.four half_range.2.le u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)⟩

def input (u : Hs 1 2 W₁) : Fourth W₁ := (input_mem u).toLp _

theorem input_ae (u : Hs 1 2 W₁) : ⇑(input u) =ᵐ[volume] ⇑(Hs.physical zero_le_one u) :=
  (input_mem u).coeFn_toLp

theorem input_sub (u v : Hs 1 2 W₁) : input (u-v) = input u - input v := by
  apply Lp.ext
  refine (input_ae _).trans ?_
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans (((input_ae u).symm.sub (input_ae v).symm).trans
    (Lp.coeFn_sub _ _).symm)

theorem input_le (u : Hs 1 2 W₁) :
    ‖input u‖ ≤ Sharp.PlaneSobolev.C (1/2) * ‖u‖ := by
  have hc := C_pos half_range
  have hb := Massive.Graph.Perturbation.four half_range.2.le u
  rw [← ofReal_norm,← ENNReal.ofReal_mul hc.le] at hb
  rw [input,Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

theorem input_continuous : Continuous input := by
  refine continuous_iff_continuousAt.mpr fun u => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h := ((show Tendsto id (𝓝 u) (𝓝 u) from tendsto_id).sub_const u).norm.const_mul
    (Sharp.PlaneSobolev.C (1/2))
  rw [sub_self,norm_zero,mul_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) h
  rw [← input_sub]
  exact input_le _

theorem strain_eq (z : PlaneEvent) :
    A.setting.list A.setting.K z = A.setting.n z • A.setting.list A.setting.χ z := by
  have he : A.setting.K z = A.setting.n z • A.setting.χ z := rfl
  simp only [Hodge.Setting.list,he,map_smul]

theorem strain_mem (t : Time s) :
    MemLp (fun x => A.setting.list A.setting.K (t,x)) 4 volume := by
  have hc := Massive.Commutator.list_smooth A.setting (CutTrace.chi_smooth A.setting)
  have he : ContDiffOn ℝ ∞ (A.setting.list A.setting.K) (Planar.strip s) :=
    (A.setting.n_smooth.smul hc).congr fun z _ => strain_eq A z
  exact ⟨(CutTrace.smooth_slice he t.property).continuous.aestronglyMeasurable,
    (GraphSource.K_bound A t).trans_lt ENNReal.ofReal_lt_top⟩

def strain (t : Time s) : Fourth Two := (strain_mem A t).toLp _

theorem strain_ae (t : Time s) :
    ⇑(strain A t) =ᵐ[volume] fun x => A.setting.list A.setting.K (t,x) :=
  (strain_mem A t).coeFn_toLp

def strainCost (K₀ : ℝ) := Massive.FaceTraces.Inputs.cost * Low.flat K₀ 2

theorem strainCost_nonneg (K₀ : ℝ) : 0 ≤ strainCost K₀ :=
  mul_nonneg (zero_le_one.trans Massive.FaceTraces.Inputs.cost_one) (Low.flat_pos K₀ 2).le

theorem strain_bound (t : Time s) : ‖strain A t‖ ≤ strainCost K₀ * η := by
  rw [strain,Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (strainCost_nonneg _) A.positive.le) ?_
  rw [strainCost,mul_assoc]
  exact GraphSource.K_bound A t

/-- Move the bounded lapse to the continuous L² path before applying Hölder. -/
theorem weighted {v : Time s → L2Class 2 (Gradient 2 W₁)} (hv : Continuous v) :
    ∃ w : Time s → L2Class 2 (Gradient 2 W₁), Continuous w ∧
      ∀ t, ⇑(w t) =ᵐ[volume] fun x => A.setting.n (t,x) • v t x := by
  classical
  let V (z : PlaneEvent) := if ht : z.1 ∈ Icc 0 s then v ⟨z.1,ht⟩ z.2 else 0
  have he (t : Time s) (x : X) : V (t,x) = v t x := dif_pos t.property
  have hc : ClassicalPath (s := s) V := ⟨v,hv,fun t => .of_forall fun x => (he t x).symm⟩
  have hn : ∀ z ∈ Planar.strip s, ‖A.setting.n z‖ ≤ massiveCost K₀ :=
    fun z hz => Massive.Correction.Bilinear.n_le A.massive hz
  obtain ⟨w,hw,hw'⟩ := hc.smul A.setting.n_smooth.continuousOn hn
  exact ⟨w,hw,fun t => (hw' t).trans (.of_forall fun x =>
    congrArg (A.setting.n (t,x) • ·) (he t x))⟩

def torsion (t : Time s) : L2Class 2 One := (GraphSource.Q_path A).choose t

theorem torsion_ae (t : Time s) :
    ⇑(torsion A t) =ᵐ[volume] fun x => A.setting.list A.setting.torsionQ (t,x) :=
  (GraphSource.Q_path A).choose_spec.2 t

theorem torsion_continuous : Continuous (torsion A) := (GraphSource.Q_path A).choose_spec.1

theorem torsion_bulk :
    eLpNorm (torsion A) 2 (intervalMeasure s) ≤ ENNReal.ofReal (2*GraphSource.torsionCost K₀ * η) := by
  have hc : ContinuousOn (A.setting.list A.setting.torsionQ) (Planar.strip s) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun w => ?_)
    have hw : w = ![w 0] := by funext i; fin_cases i; rfl
    refine (GraphSource.Q_continuous A (w 0)).congr fun z _ => ?_
    rw [← read_list, read_apply, ← hw]
    rfl
  have hm : AEStronglyMeasurable (A.setting.list A.setting.torsionQ) (Sharp.slab s) := by
    rw [Sharp.slab_closed]
    exact hc.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  rw [← GraphSource.tx_eq (torsion_ae A),Sharp.tx_two hm]
  exact GraphSource.Q_bulk A

end Curvature.Optical.Bootstrap.GraphPair.Variation
