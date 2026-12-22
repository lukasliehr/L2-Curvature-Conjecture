import Curvature.Optical.Bootstrap.Resolvent.Data
import Curvature.Optical.Massive.Commutator.Parallel
import Curvature.Optical.Massive.Correction.Bilinear.Read

/-!
# Localized test fields for the weighted ray estimate

In `st:fd112-2:weak-ray` the new covector slot is the first
slot of the gradient. Keep the two cutoff factors on the test
field, so the differentiated input remains the global field.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff)
open Sharp.Frame (ListSpace)
open Sobolev (Gradient)
open Heat (Profiles)
open BroadFace.Chart (dP)
open Massive.Correction.Bilinear (read read_apply norm_read)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {r : ℕ}

private def product (u : ListSpace 1) (v : ListSpace r) : Gradient 2 (ListSpace r) :=
  WithLp.toLp 2 fun i => u ![i] • v

private theorem product_norm (u : ListSpace 1) (v : ListSpace r) :
    ‖product u v‖ = ‖u‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← norm_read u,mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ (read u),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖u ![i] • v‖^2 = _
  rw [norm_smul,mul_pow,read_apply]

def tensor (r : ℕ) : ListSpace 1 →L[ℝ] ListSpace r →L[ℝ] Gradient 2 (ListSpace r) :=
  let B : ListSpace 1 →ₗ[ℝ] ListSpace r →ₗ[ℝ] Gradient 2 (ListSpace r) :=
    LinearMap.mk₂ ℝ product
      (fun u w v => PiLp.ext fun i => add_smul (u ![i]) (w ![i]) v)
      (fun c u v => PiLp.ext fun i => mul_smul c (u ![i]) v)
      (fun u v w => PiLp.ext fun i => smul_add (u ![i]) v w)
      (fun c u v => PiLp.ext fun i => smul_comm (u ![i]) c v)
  B.mkContinuous₂ 1 fun u v => by
    change ‖product u v‖ ≤ _
    rw [product_norm,one_mul]

theorem tensor_apply (r : ℕ) (u : ListSpace 1) (v : ListSpace r) (i : Fin 2) :
    tensor r u v i = u ![i] • v := rfl

theorem tensor_norm (r : ℕ) (u : ListSpace 1) (v : ListSpace r) :
    ‖tensor r u v‖ = ‖u‖ * ‖v‖ := product_norm u v

theorem tensor_le (r : ℕ) : ‖tensor r‖ ≤ 1 :=
  (tensor r).opNorm_le_bound₂ zero_le_one fun u v => by rw [tensor_norm,one_mul]

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {θ : X → ℝ} {F : PlaneEvent → ListSpace r}

def column (a i : Fin 2) (z : PlaneEvent) := CutTrace.coefficient A.setting a i z

def testField (θ : X → ℝ) (F : PlaneEvent → ListSpace r) (a : Fin 2) (z : PlaneEvent) :
    Gradient 2 (ListSpace r) :=
  WithLp.toLp 2 fun i => column A a i z • (θ z.2 • (θ z.2 • F z))

def dnTensor (F : PlaneEvent → ListSpace r) (z : PlaneEvent) :=
  tensor r (A.setting.list (dP A.setting.n) z) (F z)

theorem testField_apply (θ : X → ℝ) (F : PlaneEvent → ListSpace r) (a : Fin 2)
    (z : PlaneEvent) (i : Fin 2) :
    testField A θ F a z i = column A a i z • (θ z.2 • (θ z.2 • F z)) := rfl

theorem column_smooth (a i : Fin 2) : ContDiffOn ℝ ∞ (column A a i) (Planar.strip s) :=
  CutTrace.coefficient_smooth A.setting a i

theorem testField_smooth (hθ : ContDiff ℝ ∞ θ) (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (a : Fin 2) : ContDiffOn ℝ ∞ (testField A θ F a) (Planar.strip s) := by
  have ho : ContDiffOn ℝ ∞ (fun z : PlaneEvent => θ z.2) (Planar.strip s) :=
    hθ.comp_contDiffOn contDiffOn_snd
  exact (contDiffOn_piLp 2).mpr fun i => (column_smooth A a i).smul (ho.smul (ho.smul hF))

theorem dnTensor_smooth (hF : ContDiffOn ℝ ∞ F (Planar.strip s)) :
    ContDiffOn ℝ ∞ (dnTensor A F) (Planar.strip s) := by
  have hd : ContDiffOn ℝ ∞ (A.setting.list (dP A.setting.n)) (Planar.strip s) := by
    refine (A.setting.n_smooth.smul
      (Massive.Commutator.list_smooth A.setting A.v_smooth)).congr ?_
    intro z hz
    rw [Hodge.Setting.list,A.dP_eq hz,map_smul]
    rfl
  exact ((tensor r).contDiff.comp_contDiffOn hd).clm_apply hF

end Curvature.Optical.Bootstrap.WeakRay
