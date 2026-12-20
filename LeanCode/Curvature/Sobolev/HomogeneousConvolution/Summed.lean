import Curvature.Sobolev.HomogeneousConvolution
import Curvature.Weighted.WeakCalculus.Partial
import Curvature.Extension.Radial.ShellGeometry

/-!
# The unweighted top estimate after summing the shells

Each finite sum of inputs has bounded support and L² size at most that
of the original input. The uniform estimate passes through the weak
equations and then through Fatou's lemma.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Radial

open Sobolev
open Curvature.Extension.Classical (p p_pos p_continuous)

variable {K f : X → ℂ} {g : ℕ → X → ℂ} {γ : MultiIndex 3}

private theorem finite_piece_bound (f : X → ℂ) (N : ℕ) (x : X) :
    ‖∑ j ∈ Finset.range N, piece f j x‖ ≤ ‖f x‖ := by
  by_cases hx : ∃ j ∈ Finset.range N, x ∈ shell j
  · obtain ⟨j,hj,hx⟩ := hx
    rw [Finset.sum_eq_single_of_mem j hj]
    · exact norm_indicator_le_norm_self _ _
    · intro k _ hkj
      exact indicator_of_notMem (disjoint_left.mp (shell_disjoint hkj.symm) hx) _
  · push Not at hx
    rw [show (∑ j ∈ Finset.range N, piece f j x) = ∑ j ∈ Finset.range N, (shell j).indicator f x from rfl, Finset.sum_eq_zero (fun j hj ↦ indicator_of_notMem (hx j hj) f), norm_zero]
    exact norm_nonneg _

private theorem finite_weak {F : ℕ → X → ℂ}
    (h : ∀ j, HasWeakPartial ⊤ γ (F j) (g j)) (N : ℕ) :
    HasWeakPartial ⊤ γ (fun x ↦ ∑ j ∈ Finset.range N, F j x) (fun x ↦ ∑ j ∈ Finset.range N, g j x) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ ↦ by simp⟩
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact HasWeakDeriv.add ih (h N)

/-- Compatibility of finite shell sums with the weak equation. -/
theorem finite_shell_weak (hi : ∀ A, IntegrableOn K (ball 0 A)) (hf : MemLp f 2)
    (hg : ∀ j, HasWeakPartial ⊤ γ (convolve K (piece f j)) (g j)) (N : ℕ) :
    HasWeakPartial ⊤ γ (convolve K (fun x ↦ ∑ j ∈ Finset.range N, piece f j x))
      (fun x ↦ ∑ j ∈ Finset.range N, g j x) := by
  have hh (j) : ∀ᵐ x, Integrable fun z ↦ K z * piece f j (x-z) := by
    refine Dyadic.convolve_ae_integrable hi (hf.indicator (measurableSet_shell j))
      (L := 2 * shellScale j) (Eventually.of_forall fun x hx ↦ ?_)
    exact indicator_of_notMem (fun h ↦ hx.not_gt (shell_upper h)) f
  refine HasWeakDeriv.congr (finite_weak hg N) (ae_restrict_of_ae ?_) EventuallyEq.rfl
  filter_upwards [ae_all_iff.mpr hh] with x hx
  simp only [convolve, Finset.mul_sum]
  exact (integral_finsetSum _ (fun j _ ↦ hx j)).symm

theorem summed_top_bound {d : ℕ} (hd : d=1 ∨ d=2) (hK : Homogeneous ((d:ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x≠0 → ContDiffAt ℝ ∞ K x) {C : ℝ}
    (hbound : ∀ f : X → ℂ, MemLp f 2 → (∃ L : ℝ, ∀ᵐ x, L ≤ ‖x‖ → f x = 0) →
      ∃ g : X → ℂ, HasWeakPartial ⊤ γ (convolve K f) g ∧ MemLp g 2 ∧
        eLpNorm g 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume)
    (hf : MemLp (fun x ↦ p x • f x) 2)
    (hg : ∀ j, HasWeakPartial ⊤ γ (convolve K (piece f j)) (g j))
    (hgm : ∀ j, MemLp (g j) 2) (hs : ∀ᵐ x, Summable (fun j ↦ g j x)) :
    eLpNorm (fun x ↦ ∑' j, g j x) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume := by
  have hm : AEStronglyMeasurable f volume := by
    have hh := (p_continuous.inv₀ (fun x ↦ (p_pos x).ne')).aestronglyMeasurable.smul hf.1
    exact hh.congr (Eventually.of_forall fun x ↦ inv_smul_smul₀ (p_pos x).ne' _)
  have hf' : MemLp f 2 := hf.of_le hm (Eventually.of_forall fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (p_pos _).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (by simp [p]))
  let G := fun N x ↦ ∑ j ∈ Finset.range N, g j x
  have hG (N : ℕ) : AEStronglyMeasurable (G N) volume := by
    simp only [G, ← Finset.sum_apply]
    exact Finset.aestronglyMeasurable_sum _ fun j _ ↦ (hgm j).1
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) _ hG
    (hs.mono fun _ hx ↦ hx.hasSum.tendsto_sum_nat)
  filter_upwards with N
  let F := fun x ↦ ∑ j ∈ Finset.range N, piece f j x
  have hmF : AEStronglyMeasurable F volume := by
    simp only [F, ← Finset.sum_apply]
    exact Finset.aestronglyMeasurable_sum _ fun j _ ↦ hm.indicator (measurableSet_shell j)
  have hF : MemLp F 2 :=
    hf'.of_le hmF (Eventually.of_forall (finite_piece_bound _ _))
  have hL : ∀ᵐ x, 2 * shellScale N ≤ ‖x‖ → F x = 0 := by
    filter_upwards with x hx
    refine Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (fun h ↦ ?_) f
    have h' := (Finset.mem_range.mp hj).le
    exact hx.not_gt ((shell_upper h).trans_le
      (mul_le_mul_of_nonneg_left (shellScale_mono h') (by norm_num)))
  obtain ⟨v,hv,_,hb⟩ := hbound F hF ⟨_,hL⟩
  have hh := finite_shell_weak (homogeneous_integrableOn_ball hd hK h0 hc) hf' hg N
  have he : G N =ᵐ[volume] v := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using!
      HasWeakDeriv.unique hh hv
  rw [eLpNorm_congr_ae he]
  exact hb.trans (mul_le_mul_right (eLpNorm_mono (finite_piece_bound f N)) _)

end Curvature.Extension.Radial
