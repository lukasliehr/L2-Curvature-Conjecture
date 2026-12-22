import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Massive.Arrays

/-!
# Lapse bounds and logarithmic derivatives on small faces

Part 3 of `st:fd112-2:low-norms`. Compare the actual restriction to
the spatial gradient on every slice. Both time endpoints enter the
uniform multiplier bound.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.SmallFace

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ ListSpace)
open Heat (Profiles)
open Heat.Parameter (Time Lists)
open Angular (Sphere Space)
open Massive (Family Projection Ambient Admissible)
open Sobolev (classicalGradient Gradient HasWeakGradient axis)
open BroadFace.Chart (dP)
open Tensor (oneFormEquiv)

variable {K₀ η s h t : ℝ} {p : Profiles} {C : Cutoff} {q : PlaneEvent}
    (A : SmallFace C p K₀ h η s)

local notation "D" => ClosedData.cylinder 0 s X

theorem lapse_value (hq : q ∈ D) : A.setting.n q ∈ Icc (1/2:ℝ) 1 :=
  A.B.lapse _ (A.setting.mem hq).1

theorem v_eq : A.v = A.setting.kappa - A.setting.kappaBar := by
  rw [Hodge.Geometry.kappaBar,sub_sub_cancel]

theorem dP_eq (hq : q ∈ D) :
    dP A.setting.n q = A.setting.n q • A.v q := by
  apply (oneFormEquiv X).injective
  ext1 u
  rw [BroadFace.Chart.dP_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,A.v_eq,
    Pi.sub_apply,map_sub,LinearMap.sub_apply]
  exact CutTrace.lapse_derivative A.setting hq u

theorem dn_point (hq : q ∈ D) :
    A.setting.length (dP A.setting.n) q ≤ K₀*η := by
  have hb : ENNReal.ofReal (A.B.spatialLength (A.setting.Φ q)) ≤ ENNReal.ofReal (K₀*η) :=
    (le_iSup₂_of_le (A.setting.Φ q) (A.setting.mem hq).1 le_rfl).trans
      (le_self_add.trans A.bounds.lapse)
  exact (Branch.hodge_gradient (B := A.B) A.z hq).trans
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans A.input.one) A.positive.le)).mp hb)

theorem v_point (hq : q ∈ D) : A.setting.length A.v q ≤ 2*(K₀*η) := by
  have hn := (A.lapse_value hq).1
  have hh := A.dn_point hq
  rw [A.setting.list_length _ hq,Hodge.Setting.list,A.dP_eq hq,map_smul,norm_smul,
    Real.norm_of_nonneg (by linarith only [hn] : 0 ≤ A.setting.n q)] at hh
  rw [A.setting.list_length _ hq,Hodge.Setting.list]
  generalize Sharp.Frame.components _ _ _ (A.v q) = w at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_right hn (norm_nonneg w)]

theorem lapse_sup :
    eLpNorm (A.setting.length A.v) ⊤ (slab s) ≤ ENNReal.ofReal (2*(K₀*η)) ∧
    eLpNorm (A.setting.length (dP A.setting.n)) ⊤ (slab s) ≤ ENNReal.ofReal (K₀*η) := by
  constructor
  · exact eLpNormEssSup_le_of_ae_bound ((RaySup.mem_strip s).mono fun q hq =>
      (Real.norm_of_nonneg (show 0 ≤ A.setting.length A.v q from Real.sqrt_nonneg _)).trans_le
        (A.v_point hq))
  · exact eLpNormEssSup_le_of_ae_bound ((RaySup.mem_strip s).mono fun q hq =>
      (Real.norm_of_nonneg (show 0 ≤ A.setting.length (dP A.setting.n) q from
        Real.sqrt_nonneg _)).trans_le (A.dn_point hq))

theorem lapse_ray : Sharp.Q s (A.setting.length A.v) ≤ ENNReal.ofReal (2*(K₀*η)) := by
  apply eLpNormEssSup_le_of_ae_enorm_bound
  refine .of_forall fun x => ?_
  rw [enorm_eq_self]
  let f := fun t => A.setting.length A.v (t,x)
  have he : eLpNorm f 2 (time s) ≤ eLpNorm (fun _ : ℝ => 2*(K₀*η)) 2 (time s) := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ f t from Real.sqrt_nonneg _)]
    exact (A.v_point (q := (t,x)) (ClosedData.mem ht)).trans (le_abs_self _)
  have hk := A.input.one
  have hn := A.positive
  refine he.trans ?_
  have ht : time s ≠ 0 := by
    intro ht
    have he := Sharp.time_mass s
    rw [ht,Measure.coe_zero,Pi.zero_apply] at he
    exact (ENNReal.ofReal_pos.mpr A.duration).ne he
  rw [eLpNorm_const _ (by norm_num) ht,Real.enorm_of_nonneg (by positivity : 0 ≤ 2*(K₀*η)),Sharp.time_mass]
  exact mul_le_of_le_one_right zero_le (ENNReal.rpow_le_one
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal A.input.time.2)
    (by positivity))

def n (t : Time s) (x : X) := A.setting.n (t,x)
def dn (t : Time s) := classicalGradient (A.n t)

theorem n_smooth (t : Time s) : ContDiff ℝ ∞ (A.n t) :=
  CutTrace.smooth_slice A.setting.n_smooth t.property

theorem n_norm (t : Time s) : eLpNorm (A.n t) ⊤ volume ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
  have hv := A.lapse_value (q := (t,x)) (ClosedData.mem t.property)
  rw [Real.norm_of_nonneg (show 0 ≤ A.n t x from le_trans (by norm_num) hv.1)]
  exact hv.2

theorem dn_coordinate (t : Time s) (x : X) :
    ‖A.dn t x‖ ≤ 2 * √K₀ * A.setting.length (dP A.setting.n) (t,x) := by
  have hz : (t.val,x) ∈ D := ClosedData.mem t.property
  have hn : 0 ≤ A.setting.length (dP A.setting.n) (t,x) := Real.sqrt_nonneg _
  refine (ParallelFrame.norm_two_le
    (by positivity : 0 ≤ A.setting.length (dP A.setting.n) (t,x) * √K₀) ?_).trans_eq (by ring)
  intro i
  have hb := (A.B.comparison A.z _ hz (axis i)).2
  rw [Sobolev.norm_axis,one_pow,mul_one] at hb
  have hh := A.broad.one_le_length hz (dP A.setting.n) (axis i)
  rw [BroadFace.Chart.dP_apply] at hh
  have hl : A.broad.length (dP A.setting.n) (t,x) = A.setting.length (dP A.setting.n) (t,x) := by
    rw [A.setting.list_length _ hz]
    exact (A.broad.framed t.property).length_eq x _
  rw [hl] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) hn)

theorem dn_norm (t : Time s) : eLpNorm (A.dn t) 2 volume ≤ ENNReal.ofReal (2*K₀^2*η) := by
  let f (x : X) := A.setting.length (dP A.setting.n) (t,x)
  have hh : eLpNorm f 2 (A.B.P A.z t).μ ≤ ENNReal.ofReal (K₀*η) := by
    rw [(A.B.P A.z t).volume_eq.symm]
    have he := A.bounds.slice_differential t
    rw [← (A.B.geometry A.z).area_metric t.property] at he
    exact he
  have hc := (Sharp.Frame.leaf_two (A.B.P A.z t) f).2.trans (mul_le_mul_right hh _)
  have hm (x : X) : ‖A.dn t x‖ ≤ 2 * √K₀ * ‖f x‖ := by
    rw [Real.norm_of_nonneg (show 0 ≤ f x from Real.sqrt_nonneg _)]
    exact A.dn_coordinate t x
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall hm) 2).trans
    ((mul_le_mul_right hc _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_mul (by positivity)]
  have he := Real.sq_sqrt (zero_le_one.trans A.input.one)
  congr 1
  linear_combination 2 * K₀ * η * he

end Curvature.Optical.Bootstrap.SmallFace
