import Curvature.WaveAtlas.Patch.Basic
import Curvature.Einstein.NormalFlow

/-!
# Lipschitz estimate for the normal velocity

Lemma 132.22 (`st:fd203-3:flow`). The metric derivative is
bounded throughout the full wave slab. Inverting the metric and
then normalizing the first column costs the stated L³(1+c).
-/

open Filter MeasureTheory Metric Module Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Weighted (X)
open Einstein (point spacetime spacePart Sym)
open Einstein.CanonicalData (Field)
open Einstein.Iteration (openSlab isOpen_openSlab)
open Einstein.NormalFlow (W V gradient)

namespace Flow

def c (Λ : ℝ) := (2*Λ)^2

def L₁ (Λ J : ℝ) := (2*Λ)^3 * J * (1+c Λ)

def E (Λ T J : ℝ) := Real.exp (L₁ Λ J*T)

theorem point_difference (t : ℝ) (x y : X) :
    ‖point t x - point t y‖ = ‖x - y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp

end Flow

namespace Patch
open Flow
variable {Λ T J : ℝ} {Ω : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    (P : Patch Λ T J Ω h k G) {t : ℝ} {x y : X}

variable {z w : Einstein.X}
include P

theorem metric_lipschitz (hz : z ∈ openSlab (2*T)) (hw : w ∈ openSlab (2*T)) :
    ‖(G z).val - (G w).val‖ ≤ J * ‖z-w‖ := by
  have hc : Convex ℝ (openSlab (2*T)) :=
    (convex_Ioo _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (P.smooth.contDiffAt ((isOpen_openSlab _).mem_nhds hp)).differentiableAt
      (by simp)) P.first_operator hw hz

theorem inverse_lipschitz (hz : z ∈ openSlab (2*T)) (hw : w ∈ openSlab (2*T)) :
    ‖(G z).val⁻¹ - (G w).val⁻¹‖ ≤ (2*Λ)^2 * J * ‖z-w‖ := by
  have hL : 0 ≤ 2*Λ := by linarith [P.lambda]
  have h := P.metric_lipschitz hw hz
  rw [norm_sub_rev w z] at h
  rw [Matrix.inv_sub_inv (iff_of_true (P.region hz).1 (P.region hw).1)]
  refine (norm_mul_le _ _).trans ?_
  calc
    _ ≤ (2*Λ * (J * ‖z-w‖)) * (2*Λ) := by
      exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (P.region hz).2.2.1
        h (norm_nonneg _) hL)) (P.region hw).2.2.1 (norm_nonneg _)
        (mul_nonneg hL ((norm_nonneg _).trans h))
    _ = _ := by ring

theorem column_lipschitz (hz : z ∈ openSlab (2*T)) (hw : w ∈ openSlab (2*T)) :
    ‖gradient G z - gradient G w‖ ≤ (2*Λ)^2 * J * ‖z-w‖ := by
  have hh := ((G z).val⁻¹ - (G w).val⁻¹).l2_opNorm_mulVec (Sobolev.axis 0)
  rw [Matrix.sub_mulVec,map_sub,Sobolev.norm_axis,mul_one] at hh
  exact hh.trans (P.inverse_lipschitz hz hw)

theorem velocity_lipschitz (hz : z ∈ Einstein.NormalFlow.slab T univ)
    (hw : w ∈ Einstein.NormalFlow.slab T univ) :
    ‖V G z - V G w‖ ≤ L₁ Λ J * ‖z - w‖ := by
  have sub : Einstein.NormalFlow.slab T univ ⊆ openSlab (2*T) :=
    fun _ h' => Ioo_subset_Ioo (by linarith [P.time.1] : -(2*T) ≤ -T)
      (by linarith [P.time.1] : T ≤ 2*T) h'.1
  let d := fun v => (G v).val⁻¹ 0 0
  let B := (2*Λ)^2 * J * ‖z-w‖
  have hgrad : ‖gradient G z - gradient G w‖ ≤ B := P.column_lipschitz (sub hz) (sub hw)
  have hd : ‖d z - d w‖ ≤ B := by
    have H := PiLp.norm_apply_le (gradient G z - gradient G w) 0
    rw [PiLp.sub_apply,Einstein.NormalFlow.gradient_entry,
      Einstein.NormalFlow.gradient_entry] at H
    exact H.trans hgrad
  have hL := P.flow_setting.positive
  have hi : ‖(d z)⁻¹‖ ≤ 2*Λ := by
    rw [norm_inv,Real.norm_eq_abs,abs_of_neg (show d z < 0 from P.flow_setting.negative hz)]
    exact (inv_le_comm₀ (neg_pos.mpr (P.flow_setting.negative hz)) hL).mpr
      (le_neg.mpr (P.flow_setting.values hz).2.2.2.1)
  have hv (a) (ha : a ∈ Einstein.NormalFlow.slab T univ) :
      d a • V G a = gradient G a := smul_inv_smul₀ (P.flow_setting.negative ha).ne _
  have he : d z • (V G z - V G w) =
      (gradient G z - gradient G w) - (d z - d w) • V G w := by
    rw [smul_sub,hv z hz,sub_smul,hv w hw]
    abel
  calc
    _ = ‖(d z)⁻¹ • (d z • (V G z - V G w))‖ :=
      congrArg norm (inv_smul_smul₀ (show d z ≠ 0 from (P.flow_setting.negative hz).ne) _).symm
    _ ≤ 2*Λ * (B + B * c Λ) := by
      rw [norm_smul,he]
      refine mul_le_mul hi ((norm_sub_le _ _).trans (add_le_add hgrad ?_))
        (norm_nonneg _) hL.le
      rw [norm_smul]
      exact mul_le_mul hd (P.flow_setting.speed hw) (norm_nonneg _) ((norm_nonneg _).trans hd)
    _ = _ := by unfold B L₁ c; ring

theorem W_lipschitz (ht : t ∈ Ioo (-T) T) (x y : X) :
    ‖W G (t,x) - W G (t,y)‖ ≤ L₁ Λ J * ‖x-y‖ := by
  have hx : point t x ∈ Einstein.NormalFlow.slab T univ :=
    Einstein.NormalFlow.point_mem.mpr ⟨ht,trivial⟩
  have hy : point t y ∈ Einstein.NormalFlow.slab T univ :=
    Einstein.NormalFlow.point_mem.mpr ⟨ht,trivial⟩
  have hh := P.velocity_lipschitz hx hy
  rw [point_difference] at hh
  have hs : W G (t,x) - W G (t,y) =
      spacePart (V G (point t x) - V G (point t y)) :=
    (map_sub Einstein.CanonicalData.spatialOut _ _).symm
  rw [hs]
  exact (Einstein.NormalFlow.spacePart_le _).trans hh

end Patch
end Curvature.WaveAtlas
