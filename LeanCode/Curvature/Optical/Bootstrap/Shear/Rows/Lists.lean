import Curvature.Optical.Bootstrap.Defect
import Curvature.Optical.Bootstrap.Resolvent.Data
import Curvature.Optical.Massive.Commutator.Parallel
import Curvature.Optical.Massive.Correction.Bilinear.Read

/-!
# Component maps for the shear equation

For `st:fd112-2:shear`, separate the differentiated trace from
the three quadratic terms. Insertion of half the metric is a fixed
map in these lists, with the differentiating slot first.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Shear

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace Word SlabField)
open Sobolev (Gradient)
open Heat (Profiles)
open BroadFace.Chart (dP)
open Massive.Correction.Bilinear (read read_apply norm_read)
open Massive.Commutator (list_smooth)
open Tensor (oneFormEquiv)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def scale : ListSpace 1 →L[ℝ] ListSpace 0 →L[ℝ] ListSpace 1 :=
  ((ContinuousLinearMap.lsmul ℝ (E := ListSpace 1) ℝ).comp
    (EuclideanSpace.proj (Fin.elim0 : Word 0))).flip

theorem scale_apply (u : ListSpace 1) (f : ListSpace 0) (i : Fin 2) :
    scale u f ![i] = f Fin.elim0 * u ![i] := rfl

def insertTrace : ListSpace 1 →L[ℝ] Gradient 2 (ListSpace 2) :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => WithLp.toLp 2 fun w =>
      (1/2:ℝ) * u ![i] * (if w 0 = w 1 then 1 else 0)
    map_add' u v := by
      refine PiLp.ext fun i => PiLp.ext fun w => ?_
      simp only [PiLp.add_apply]
      ring
    map_smul' c u := by
      refine PiLp.ext fun i => PiLp.ext fun w => ?_
      simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul]
      ring }

theorem insertTrace_apply (u : ListSpace 1) (i j k : Fin 2) :
    insertTrace u i ![j,k] = 1/2 * u ![i] * (if j = k then 1 else 0) := rfl

theorem insertTrace_norm (u : ListSpace 1) :
    ‖insertTrace u‖ = 1/√2 * ‖u‖ := by
  let e : Fin 2 × Fin 2 ≃ Word 2 :=
    ⟨fun p => ![p.1,p.2],fun w => (w 0,w 1),fun _ => rfl,fun _ => by
      funext i
      fin_cases i <;> rfl⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← norm_read u,mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ (read u),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2,← e.sum_comp,Fintype.sum_prod_type,read_apply]
  have he (j k) : e (j,k) = ![j,k] := rfl
  simp [he,insertTrace_apply,Real.norm_eq_abs]
  ring

theorem insertTrace_opNorm : ‖insertTrace‖ = 1/√2 := by
  refine le_antisymm (insertTrace.opNorm_le_bound (by positivity)
    fun u => (insertTrace_norm u).le) ?_
  let u : ListSpace 1 := EuclideanSpace.single ![0] 1
  have hu : ‖u‖ = 1 := by simp [u]
  simpa only [insertTrace_norm,hu,mul_one] using insertTrace.le_opNorm u

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent}

def tauDn (z : PlaneEvent) :=
  scale (A.setting.list (dP A.setting.n) z) (A.setting.list (scalarField A.tau) z)

def source (z : PlaneEvent) :=
  (1/2 : ℝ) • tauDn A z +
  A.setting.n z • Defect.contract (A.setting.list A.setting.χ z) (A.setting.list A.setting.zeta z) +
  A.setting.n z • scale (A.setting.list A.setting.kappaBar z) (A.setting.list (scalarField A.tau) z)

def remainder (z : PlaneEvent) := (1/2 : ℝ) • (A.setting.n z • A.setting.list A.w z)

theorem tauDn_smooth : ContDiffOn ℝ ∞ (tauDn A) (Planar.strip s) := by
  have hd : ContDiffOn ℝ ∞ (A.setting.list (dP A.setting.n)) (Planar.strip s) := by
    refine (A.setting.n_smooth.smul (list_smooth A.setting A.v_smooth)).congr ?_
    intro z hz
    rw [Hodge.Setting.list,A.dP_eq hz,map_smul]
    rfl
  exact (scale.contDiff.comp_contDiffOn hd).clm_apply
    (list_smooth A.setting (Low.scalar_smooth A.setting.τ_smooth))

theorem source_smooth : ContDiffOn ℝ ∞ (source A) (Planar.strip s) := by
  have hh := list_smooth A.setting (CutTrace.chi_smooth A.setting)
  have hz := list_smooth A.setting A.setting.zeta_smooth
  have hk := list_smooth A.setting A.setting.kappaBar_smooth
  have ht := list_smooth A.setting (Low.scalar_smooth A.setting.τ_smooth)
  exact (((tauDn_smooth A).const_smul (1/2:ℝ)).add (A.setting.n_smooth.smul
    ((Defect.contract.contDiff.comp_contDiffOn hh).clm_apply hz))).add
      (A.setting.n_smooth.smul ((scale.contDiff.comp_contDiffOn hk).clm_apply ht))

theorem one_entry (F : SlabField 0 1) (z : PlaneEvent) (i : Fin 2) :
    A.setting.list F z ![i] = oneFormEquiv X (F z) (A.setting.e z.1 z.2 i) :=
  Defect.one _ _ _

theorem scalar_entry (f : PlaneEvent → ℝ) (z : PlaneEvent) :
    A.setting.list (scalarField f) z Fin.elim0 = f z := by
  rw [Hodge.Setting.list,Sharp.Frame.components_apply,Tensor.scalar_component,
    scalarField,LinearEquiv.apply_symm_apply]

theorem trace_derivative (hz : z ∈ Planar.strip s) (i : Fin 2) :
    oneFormEquiv X (dP A.setting.traceK z) (A.setting.e z.1 z.2 i) =
      tauDn A z ![i] + A.setting.n z * A.setting.list A.w z ![i] := by
  have hn := (CutTrace.smooth_slice A.setting.n_smooth hz.1).differentiable (by simp) z.2
  have ht := (CutTrace.smooth_slice A.setting.τ_smooth hz.1).differentiable (by simp) z.2
  rw [tauDn,scale_apply,scalar_entry,one_entry,one_entry]
  simp only [SmallFace.w,SmallFace.tau,Hodge.Geometry.w,Hodge.Geometry.traceK,
    Hodge.Geometry.dP,BroadFace.Chart.dP_apply,fderiv_fun_mul hn ht,
    add_apply,smul_apply,smul_eq_mul]
  ring

end Curvature.Optical.Bootstrap.Shear
