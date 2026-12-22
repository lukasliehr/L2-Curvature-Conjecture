import Curvature.Optical.Bootstrap.Joint.Iteration.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Iteration in the bulk spaces for the joint estimate

In step 4 of `st:fd112-2:mass`, use the known fixed point in
product L². The mixed sum is lower semicontinuous in this norm,
because each Fourier block is a continuous map of L² classes.
Only the iterates need an a priori finite mixed sum.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff time realProject)
open Resolvent (Slab mixed)
open Fourier.ProductL2 (isometry toSlices_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable (C : Cutoff) {s : ℝ}

private theorem projected {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) [SFinite ν] [SeparableSpace (Lp ℝ 2 ν)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]
    (D : Lp E 2 ν →L[ℝ] Lp E 2 ν) :
    LowerSemicontinuous (fun f : Lp E 2 (μ.prod ν) =>
      eLpNorm (fun t => D (Fourier.ProductL2.slice ν f t)) 2 μ) := by
  let S := isometry (E := E) ℝ μ ν
  have he (f : Lp E 2 (μ.prod ν)) :
      eLpNorm (fun t => D (Fourier.ProductL2.slice ν f t)) 2 μ =
        ‖D.compLpL 2 μ (S f)‖ₑ := by
    have hs : ⇑(S f) =ᵐ[μ] Fourier.ProductL2.slice ν f := toSlices_apply f
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae ((D.coeFn_compLpL (S f)).trans (hs.fun_comp D)).symm
  simp_rw [he]
  exact ((D.compLpL 2 μ).continuous.comp S.continuous).enorm.lowerSemicontinuous

theorem mixed_lowerSemicontinuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    LowerSemicontinuous (fun u : Slab s E => mixed C s u) := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
    (Fourier.separable_euclidean_L2 2 ℝ).1
  have he (u : Slab s E) : mixed C s u = Planar.Bands.realFourier C 2 s u :=
    Massive.EnergyProduct.fourier_eq C (Lp.memLp u)
  simp_rw [he,Planar.Bands.realFourier]
  exact lowerSemicontinuous_tsum fun j =>
    projected (time s) (volume : Measure X) (realProject (E := E) C j)

theorem size_lowerSemicontinuous : LowerSemicontinuous (size C (s := s)) :=
  ((mixed_lowerSemicontinuous C).comp continuous_fst).add
    ((mixed_lowerSemicontinuous C).comp continuous_snd)

theorem iteration {x b : System s} {T : System s →ₗ[ℝ] System s}
    (hx : x = b + T x) (ht : ∀ y, ‖T y‖ ≤ (1/2:ℝ) * ‖y‖)
    (hm : ∀ y, size C y < ⊤ → size C (T y) ≤ (1/2:ℝ≥0∞) * size C y)
    (hb : size C b < ⊤) : size C x ≤ 2 * size C b := by
  let y : ℕ → System s := Nat.rec 0 (fun _ v => b + T v)
  have hy (n : ℕ) : y (n+1) = b + T (y n) := rfl
  have h₀ : y 0 = 0 := rfl
  have bound (n : ℕ) : size C (y n) ≤ 2 * size C b := by
    induction n with
    | zero => rw [h₀,size_zero]; exact zero_le
    | succ n ih =>
      have hf := ih.trans_lt (ENNReal.mul_lt_top (by norm_num) hb)
      rw [hy]
      refine (size_add C _ _).trans ((add_le_add le_rfl
        ((hm _ hf).trans (mul_le_mul_right ih _))).trans_eq ?_)
      rw [← mul_assoc,ENNReal.div_mul_cancel (by norm_num) (by norm_num),one_mul,two_mul]
  have err (n : ℕ) : ‖y n - x‖ ≤ (1/2:ℝ)^n * ‖x‖ := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      have he : y (n+1) - x = T (y n - x) := by
        rw [hy,map_sub]
        exact (congrArg (b + T (y n) - ·) hx).trans (add_sub_add_left_eq_sub _ _ _)
      rw [he,pow_succ',mul_assoc]
      exact (ht _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const ‖x‖
  rw [zero_mul] at hl
  have hc : Tendsto y atTop (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) err hl)
  exact ((size_lowerSemicontinuous C).isClosed_preimage (2 * size C b)).mem_of_tendsto
    hc (.of_forall bound)

end Curvature.Optical.Bootstrap.Joint
