import Curvature.Optical.Bootstrap.GraphPair.Variation.Operator
import Curvature.Optical.Bootstrap.GraphPair.Velocity
import Curvature.Optical.Bootstrap.GraphSource

/-!
# The shifted equation at a frozen input

Step 3 of `st:fd113-1:graph-pair`. Subtract the variation at a
fixed order-one input. Use the incoming equation in distributions
to identify the resulting right hand side without putting the
curvature datum in the operator domain.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.Graph (Models)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)
open Planar.Bands (extend extend_mem)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

local notation "X₂" => L2Class 2 W₁
local notation "V" => Hs 1 2 W₁

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

local notation "Y" => Lp W₁ (4/3) (volume : Measure X)

local instance : Fact ((1:ℝ≥0∞) ≤ 4/3) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),one_mul]; norm_num⟩

open Sobolev.VectorDistribution (L1Loc)
open Massive.Slice (list list_ae)
open GraphSource (error error_bound errorCost weak_equation localField incoming_smooth)

def source (t : Time s) : Y := (error_bound A).path.choose t

theorem source_ae (t : Time s) : ⇑(source A t) =ᵐ[volume] fun x => error A (t,x) :=
  (error_bound A).path.choose_spec.2 t

theorem source_continuous : Continuous (source A) :=
  (error_bound A).path.choose_spec.1

theorem source_bulk :
    eLpNorm (source A) 2 (Hodge.intervalMeasure s) ≤ ENNReal.ofReal (errorCost K₀ * η^2) :=
  (GraphSource.tx_eq (source_ae A)).symm.trans_le (error_bound A).bound

def residual (t : Time s) (w : V) := lambdaPath A t - shift A M t w
def forcing (t : Time s) (w : V) := source A t - variation A M t w
def speed (t : Time s) (w : V) := velocity A M t (forcing A M t w)

theorem residual_joint : Continuous (fun z : Time s × V => residual A M z.1 z.2) :=
  ((lambdaPath_continuous A).comp continuous_fst).sub (shift_strong A M).joint

theorem residual_self (t : Time s) : residual A M t (U₁ A M t) = 0 := by
  rw [residual,shift_U₁,sub_self]

theorem speed_joint (hL : 1 ≤ L) : Continuous (fun z : Time s × V => speed A M z.1 z.2) := by
  obtain ⟨R,_,hR⟩ := variation_uniform A M hL
  have hC := (Sharp.PlaneSobolev.C_pos Massive.Slice.half).le
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hi : Tendsto (fun u : Time s × V => speed A M u.1 u.2 - speed A M u.1 z.2)
      (𝓝 z) (𝓝 0) := by
    have hh := ((continuous_snd.tendsto z).sub_const z.2).norm.const_mul
      (2 * Sharp.PlaneSobolev.C (1/2) * R)
    rw [sub_self,norm_zero,mul_zero] at hh
    refine squeeze_zero_norm (fun u => (velocity_bound A M u.1 (forcing A M u.1 u.2)
      (forcing A M u.1 z.2)).trans ?_) hh
    rw [forcing,forcing,sub_sub_sub_cancel_left,mul_assoc (2 * Sharp.PlaneSobolev.C (1/2)) R]
    exact mul_le_mul_of_nonneg_left ((hR u.1 z.2 u.2).trans_eq (by rw [norm_sub_rev z.2 u.2])) (by positivity)
  have hc : Continuous (fun t => speed A M t z.2) :=
    velocity_continuous A M ((source_continuous A).sub (variation_continuous A M hL continuous_const))
  simpa only [ContinuousAt,Function.comp_def,sub_add_cancel,zero_add] using
    hi.add ((hc.tendsto z.1).comp (continuous_fst.tendsto z))

local notation "J" => Time.Domain.closedInterval A.duration
open SectionCurl.Commutator (D T D_smooth)

def rateField (t : Time s) : L1Loc 2 ℂ W₁ :=
  localField (D_smooth («J» := J) T (incoming_smooth A)) t

theorem rateField_ae (t : Time s) :
    (rateField A t).repr =ᵐ[volume] fun x => GraphSource.rate A (t,x) := by
  unfold rateField localField
  refine EventuallyEq.trans (L1Loc.repr_ofFunction ℂ _) (.of_forall fun x => ?_)
  exact GraphSource.extend A (GraphSource.interior A) (ClosedData.mem t.property)

theorem speed_weak (t : Time s) (w : V) :
    block₁.weakExpr (A.family.slice t).toPlane (list (speed A M t w)) +
      Complex.I • L1Loc.injection (list (speed A M t w)) =
        L1Loc.injection (rateField A t - dualList (variation A M t w)) := by
  have h₁ : list (datumL2 A t) = localField (GraphSource.datum_smooth A) t :=
    L1Loc.ext ((list_ae _).trans ((datumL2_ae A t).trans (L1Loc.repr_ofFunction ℂ _).symm))
  have h₂ : dualList (source A t) = localField (GraphSource.error_smooth A) t :=
    L1Loc.ext ((dualList_ae _).trans ((source_ae A t).trans (L1Loc.repr_ofFunction ℂ _).symm))
  rw [speed,velocity_weak,h₁,forcing,map_sub,map_sub,h₂,map_sub,rateField,weak_equation,
    add_sub_assoc]

end Curvature.Optical.Bootstrap.GraphPair
