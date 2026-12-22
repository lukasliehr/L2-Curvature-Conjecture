import Curvature.Optical.Bootstrap.Shear.Rows
import Curvature.Optical.Bootstrap.Integrated.Primitive
import Curvature.Optical.Hodge.TraceGradient

/-!
# Transport of the trace gradient in the joint system

For step 1 of `st:fd112-2:mass`, contract the two old tensor slots
with the shear and leave the derivative direction free. Both trace
insertions vanish. This puts the full weighted second form in the
equation before any substitutions of weak derivatives.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Trace

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace Smooth Slab)
open Heat (Profiles)
open Sobolev (Gradient)
open Integrated (term)
open BroadFace.Chart (dP)
open Massive.Correction.Bilinear (read read_apply norm_read second_list)
open Tensor (oneFormEquiv metricPair)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

local notation "One" => ListSpace 1
local notation "Two" => ListSpace 2
local notation "Three" => Gradient 2 (ListSpace 2)

def identity : Two := WithLp.toLp 2 fun w => if w 0 = w 1 then 1 else 0

def scale : ℝ →L[ℝ] One →L[ℝ] One := ContinuousLinearMap.lsmul ℝ (E := One) ℝ

private def rows (u : Two) (g : Three) : One :=
  WithLp.toLp 2 fun w => ⟪u,g (w 0)⟫_ℝ

def contract : Two →L[ℝ] Three →L[ℝ] One :=
  let B : Two →ₗ[ℝ] Three →ₗ[ℝ] One := LinearMap.mk₂ ℝ rows
    (fun u v g => PiLp.ext fun w => inner_add_left u v (g (w 0)))
    (fun c u g => PiLp.ext fun w => real_inner_smul_left u (g (w 0)) c)
    (fun u g k => PiLp.ext fun w => inner_add_right u (g (w 0)) (k (w 0)))
    (fun c u g => PiLp.ext fun w => real_inner_smul_right u (g (w 0)) c)
  B.mkContinuous₂ 1 fun u g => by
    change ‖rows u g‖ ≤ _
    rw [one_mul,← norm_read]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ g,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖⟪u,g i⟫_ℝ‖ ^ 2 ≤ _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u (g i)) 2

theorem contract_apply (u : Two) (g : Three) (i : Fin 2) :
    contract u g ![i] = ⟪u,g i⟫_ℝ := rfl

theorem contract_insert {u : Two} (hu : u ∈ Massive.stf ℝ) (v : One) :
    contract u (Shear.insertTrace v) = 0 := by
  have ht := hu.2
  rw [Fin.sum_univ_two] at ht
  apply Resolvent.Columns.one_ext
  intro i
  simp [contract_apply,Massive.inner_two,Shear.insertTrace_apply,Fin.sum_univ_two]
  linear_combination (1/2 * v ![i]) * ht

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent}

local notation "e" => A.setting.e (Prod.fst z) (Prod.snd z)

def D₀ (z : PlaneEvent) :=
  A.setting.n z • (A.setting.list A.H z + (3*A.tau z/2 + A.setting.defect z) • identity)

def quadratic (z : PlaneEvent) :=
  ⟪A.setting.list A.H z,A.setting.list A.H z⟫_ℝ - A.tau z ^ 2 / 2

def rhs (w : PlaneEvent → One) (g : PlaneEvent → Three) (b : PlaneEvent → One) :=
  -term Defect.contract (D₀ A) w - (2 : ℝ) • term contract (A.setting.list A.H) g -
    term scale A.tau b + term scale.flip (A.setting.list (dP A.setting.n)) (quadratic A)

theorem D₀_smooth : ContDiffOn ℝ ∞ (D₀ A) (Planar.strip s) :=
  A.setting.n_smooth.smul ((Shear.smooth A).add
    ((((contDiffOn_const.mul A.setting.τ_smooth).div_const _).add
      A.setting.defect_smooth).smul contDiffOn_const))

theorem quadratic_smooth : ContDiffOn ℝ ∞ (quadratic A) (Planar.strip s) :=
  ((Shear.smooth A).inner ℝ (Shear.smooth A)).sub ((A.setting.τ_smooth.pow 2).div_const _)

theorem dP_smooth {u : PlaneEvent → ℝ} (h : 0 < s) (hu : ContDiffOn ℝ ∞ u (Planar.strip s)) :
    Smooth s (dP u) := by
  intro i j
  simp only [Tensor.oneForm_component,BroadFace.Chart.dP_apply]
  exact (Slab.spatial (f := fun t x => u (t,x)) h hu).clm_apply contDiffOn_const

theorem w_smooth : ContDiffOn ℝ ∞ (A.setting.list A.w) (Planar.strip s) :=
  Massive.Commutator.list_smooth A.setting (dP_smooth A.duration A.setting.τ_smooth)

theorem metric_list (hz : z ∈ Planar.strip s) :
    A.setting.list A.setting.metric z = identity := by
  apply Low.pair_ext
  intro i j
  rw [second_list,CutTrace.second,A.setting.metric_apply]
  exact A.setting.ortho hz i j

theorem D₀_eq (hz : z ∈ Planar.strip s) :
    D₀ A z = A.setting.n z • A.setting.list A.setting.traceCoefficient z := by
  rw [D₀,← metric_list A hz]
  simp only [Hodge.Setting.list,Hodge.Geometry.traceCoefficient,map_add,map_smul]

theorem dot_entry (hz : z ∈ Planar.strip s) (i : Fin 2) :
    Defect.contract (D₀ A z) (A.setting.list A.w z) ![i] =
      A.setting.n z * oneFormEquiv X
        (A.setting.dot A.setting.traceCoefficient A.setting.w z) (e i) := by
  rw [D₀_eq A hz,map_smul,smul_apply,PiLp.smul_apply,smul_eq_mul,Defect.contract_apply,
    A.setting.dot_eq hz (A.setting.ortho hz)]
  simp only [second_list,CutTrace.second,Shear.one_entry,Matrix.cons_val_zero]

theorem contract_entry (hz : z ∈ Planar.strip s) (i : Fin 2) :
    contract (A.setting.list A.H z) (Resolvent.gradient A (A.setting.list A.setting.χ) z) ![i] =
      metricPair (A.setting.flat z) 0 2 (A.setting.h z)
        (A.setting.spatial A.setting.weighted hz.1 z.2 (e i)) := by
  have hu := (A.hats hz).1
  rw [Shear.gradient_eq A hz,map_add,map_add,contract_insert hu,contract_insert hu,
    add_zero,add_zero,contract_apply]
  let V := A.setting.spatial A.setting.weighted hz.1 z.2 (e i)
  refine Eq.trans ?_ (A.setting.list_pair A.H (fun _ => V) hz).symm
  apply congrArg (inner ℝ (A.setting.list A.H z))
  apply Low.pair_ext
  intro j k
  rw [Shear.gradient_entry A (Shear.field_smooth A) hz,second_list]
  rfl

theorem quadratic_eq (hz : z ∈ Planar.strip s) :
    quadratic A z = A.setting.length A.setting.h z ^ 2 - A.setting.τ z ^ 2 / 2 := by
  rw [quadratic,← A.setting.list_pair A.H A.H hz,A.setting.h_sq hz]

theorem pointwise (hz : z ∈ Planar.strip s) :
    A.setting.list (A.setting.Dt A.w) z =
      rhs A (A.setting.list A.w) (Resolvent.gradient A (A.setting.list A.setting.χ))
        (A.setting.list (dP (A.setting.n * A.setting.defect))) z := by
  apply Resolvent.Columns.one_ext
  intro i
  simp only [rhs,term,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,
    PiLp.add_apply,PiLp.sub_apply,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul,
    dot_entry A hz,contract_entry A hz,quadratic_eq A hz,ContinuousLinearMap.flip_apply]
  rw [scale,ContinuousLinearMap.lsmul_apply,ContinuousLinearMap.lsmul_apply,
    PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,Shear.one_entry,Shear.one_entry,
    Shear.one_entry,← neg_mul]
  exact A.setting.trace_gradient hz (e i)

theorem equation :
    Hodge.WeakTime s (A.setting.list A.w)
      (rhs A (A.setting.list A.w) (Resolvent.gradient A (A.setting.list A.setting.χ))
        (A.setting.list (dP (A.setting.n * A.setting.defect)))) := by
  have he := Energy.time_weak A.setting A.planar (fun _ _ => rfl) (fun _ _ => rfl)
    (dP_smooth A.duration A.setting.τ_smooth)
  refine Sobolev.HasWeakDeriv.congr he EventuallyEq.rfl ?_
  rw [← Sharp.slab_open]
  exact (RaySup.mem_strip s).mono fun _ hz => pointwise A hz

end Curvature.Optical.Bootstrap.Joint.Trace
