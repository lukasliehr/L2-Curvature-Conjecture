import Curvature.Sobolev.ThreeCutoff
import Curvature.Wave.CompactPartial

/-!
# Integration along a bounded divergence-free field

In `st:initial-frequency:divergence-identities`, only the sum of
the three partials of the flux is integrable a priori.  Integrate
compact partials first, then pass to the limit along expanding balls.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Initial.Transverse
open Sobolev (Domain axis cutoffR)

variable {Z : Domain 3 → Domain 3} {g : Domain 3 → ℝ}

theorem compact_integral (hZ : ContDiff ℝ 1 Z)
    (hdiv : ∀ x, ∑ i, fderiv ℝ Z x (axis i) i = 0)
    (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    (∫ x, fderiv ℝ g x (Z x)) = 0 := by
  let Y (i : Fin 3) (x : Domain 3) := g x * Z x i
  have hc (i : Fin 3) : ContDiff ℝ 1 (Y i) :=
    hg.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hZ)
  have he (x : Domain 3) :
      fderiv ℝ g x (Z x) = ∑ i, fderiv ℝ (Y i) x (axis i) := by
    calc
      _ = g x * (∑ i, fderiv ℝ Z x (axis i) i) + fderiv ℝ g x (∑ i, Z x i • axis i) := by
        rw [hdiv,Sobolev.sum_coord_axis,mul_zero,zero_add]
      _ = _ := by
        rw [Finset.mul_sum,map_sum,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
          (hZ.differentiable one_ne_zero x).hasFDerivAt
        change _ = fderiv ℝ (fun y => g y * (EuclideanSpace.proj i ∘ Z) y) x (axis i)
        rw [fderiv_fun_mul (hg.differentiable one_ne_zero x) h.differentiableAt,h.fderiv,
          add_apply,smul_apply,smul_apply,map_smul]
        rfl
  have hi (i : Fin 3) : Integrable (fun x => fderiv ℝ (Y i) x (axis i)) volume ∧
      (∫ x, fderiv ℝ (Y i) x (axis i)) = 0 :=
    Wave.integral_compact_partial i (g := Y i) hk.mul_right
      (((hc i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (fun x => ((hc i).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt _)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  exact Finset.sum_eq_zero fun i _ => (hi i).2

private theorem cutoff_bound :
    ∃ B : ℝ, ∀ n : ℕ, ∀ x v : Domain 3, ‖fderiv ℝ (cutoffR (n+1)) x v‖ ≤ B * ‖v‖ := by
  have hk : HasCompactSupport (fderiv ℝ (Sobolev.cutoff : Domain 3 → ℝ)) :=
    Sobolev.cutoff_compact.fderiv ℝ
  obtain ⟨C,hb⟩ := hk.exists_bound_of_continuous
    (Sobolev.cutoff_smooth.continuous_fderiv (by simp))
  refine ⟨C,fun n x v => ?_⟩
  have hd : fderiv ℝ (cutoffR (n+1)) x = (fderiv ℝ Sobolev.cutoff (((n:ℝ)+1)⁻¹ • x)).comp
      (((n:ℝ)+1)⁻¹ • ContinuousLinearMap.id ℝ (Domain 3)) :=
    ((Sobolev.cutoff_smooth.differentiable (by simp) _).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ((n:ℝ)+1)⁻¹)).fderiv
  rw [hd,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply]
  refine ((fderiv ℝ Sobolev.cutoff _).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (hb _) (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by simp))) (by positivity) ((norm_nonneg _).trans (hb 0))

theorem integral_directional {C : ℝ} (hZ : ContDiff ℝ 1 Z) (hb : ∀ x, ‖Z x‖ ≤ C)
    (hdiv : ∀ x, ∑ i, fderiv ℝ Z x (axis i) i = 0)
    (hg : ContDiff ℝ 1 g) (hi : Integrable g volume)
    (hd : Integrable (fun x => fderiv ℝ g x (Z x)) volume) :
    (∫ x, fderiv ℝ g x (Z x)) = 0 := by
  obtain ⟨B,hB⟩ := cutoff_bound
  have hp : 0 ≤ B := by
    have hh := (norm_nonneg _).trans (hB 0 0 (axis 0))
    rwa [Sobolev.norm_axis,mul_one] at hh
  let χ (n : ℕ) := cutoffR (n+1)
  let A (n : ℕ) (x : Domain 3) := χ n x * g x
  let D (n : ℕ) (x : Domain 3) := fderiv ℝ (A n) x (Z x)
  let G (x : Domain 3) := ‖fderiv ℝ g x (Z x)‖ + ‖g x‖ * (B * C)
  have hc (n : ℕ) : ContDiff ℝ 1 (χ n) := (Sobolev.cutoffR_smooth _).of_le (by simp)
  have ha (n : ℕ) : ContDiff ℝ 1 (A n) := (hc n).mul hg
  have he (n : ℕ) : (∫ x, D n x) = 0 := compact_integral hZ hdiv (ha n)
    (Sobolev.cutoffR_compact (by positivity : 0 < (n:ℝ)+1)).mul_right
  have hm (n : ℕ) : AEStronglyMeasurable (D n) volume :=
    (((ha n).continuous_fderiv one_ne_zero).clm_apply hZ.continuous).aestronglyMeasurable
  have hG : Integrable G volume := hd.norm.add (hi.norm.mul_const _)
  have hbound (n : ℕ) (x : Domain 3) : ‖D n x‖ ≤ G x := by
    unfold D A G
    rw [fderiv_fun_mul ((hc n).differentiable one_ne_zero x)
      (hg.differentiable one_ne_zero x),add_apply,smul_apply,smul_apply]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ χ n x from Sobolev.cutoff_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Sobolev.cutoff_le_one _)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hB n x _).trans
        (mul_le_mul_of_nonneg_left (hb x) hp)) (norm_nonneg _)
  have ht (x : Domain 3) : Tendsto (fun n => D n x) atTop (𝓝 (fderiv ℝ g x (Z x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)] with n hn
    have heq : A n =ᶠ[𝓝 x] g := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hn)] with y hy
      have hh : χ n y = 1 := Sobolev.cutoff_scaled_one (by positivity) (by
        change ‖y‖ < (n:ℝ) at hy
        linarith)
      simp only [A,hh,one_mul]
    simp only [D,heq.fderiv_eq]
  have hlim := tendsto_integral_of_dominated_convergence G hm hG
    (fun n => .of_forall (hbound n)) (.of_forall ht)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n => (he n).symm))

end Curvature.Initial.Transverse
