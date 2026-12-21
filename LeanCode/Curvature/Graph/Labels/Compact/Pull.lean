import Curvature.Weighted.Elliptic.Low.Pieces

/-!
# Compact patch estimates for second weak derivatives

For `st:fd030-3:labels` estimate each multi-index by the
sum of the lengths of the value, gradient and ordered Hessian
in the source chart. The estimates are uniform in the function.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels.Compact

open Weighted (LocalSobolev derivative hessian degree JetIndex Region vol)
open Weighted.Elliptic (CoreAtlas LocalScalar target transition)
open Sobolev (axis)


def length (f : X → ℝ) (x : X) := ‖f x‖ + ‖Weighted.gradient ⊤ f x‖ + ‖hessian ⊤ f x‖

theorem pair_le (f : X → ℝ) (x v w : X) :
    ‖Graph.second ⊤ f x v w‖ ≤ 9 * ‖v‖ * ‖w‖ * ‖hessian ⊤ f x‖ := by
  let L := Graph.second ⊤ f x
  have hh (i : Fin 3) : ‖L (axis i) w‖ ≤ 3 * (‖w‖ * ‖hessian ⊤ f x‖) := by
    rw [applied_sum]
    refine (norm_sum_le _ _).trans ?_
    have he (j : Fin 3) : ‖L (axis i) (axis j)‖ ≤ ‖hessian ⊤ f x‖ := by
      unfold L
      rw [second_axis]
      exact (PiLp.norm_apply_le (hessian ⊤ f x i) j).trans (PiLp.norm_apply_le _ i)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      (norm_smul_le (w j) (L (axis i) (axis j))).trans
        (mul_le_mul (PiLp.norm_apply_le w j) (he j) (norm_nonneg _) (norm_nonneg _)))
  change ‖L v w‖ ≤ _
  rw [applied_sum L v,sum_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [smul_apply]
  calc
    _ ≤ ∑ _ : Fin 3, ‖v‖ * (3 * (‖w‖ * ‖hessian ⊤ f x‖)) :=
      Finset.sum_le_sum fun i _ => (norm_smul_le _ _).trans (mul_le_mul
        (PiLp.norm_apply_le v i) (hh i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp; ring

variable {f : X → ℝ} {K : Set X} {P : OpenPartialHomeomorph X X}

theorem restrict_weak (hf : LocalSobolev ⊤ 2 f) (V : Region) :
    WeakTwo V 2 f (Graph.first ⊤ f) (Graph.second ⊤ f) := by
  have h := (localW2_two.mpr hf).weakTwo
  exact ⟨⟨h.value.mono (subset_univ _),fun i => (h.first i).mono (subset_univ _),
    fun i => (h.weak i).restrict le_top⟩,fun i j => (h.second i j).mono (subset_univ _),
    fun i j => (h.hessian i j).restrict le_top⟩

theorem pull_ae (hk : IsCompact K) (hs : K ⊆ P.source) (hP : ContDiffOn ℝ ∞ P P.source)
    (hi : ContDiffOn ℝ 1 P.symm P.target) :
    ∃ C : ℝ, ∀ {f : X → ℝ}, LocalSobolev ⊤ 2 f → ∀ α : JetIndex 2,
      ∀ᵐ x ∂volume.restrict K, ‖derivative (src P) α.val (f ∘ P) x‖ ≤
        C * ‖(length f ∘ P) x‖ := by
  have hd := hP.fderiv_of_isOpen P.open_source (m := ∞) (by simp)
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (hd.continuousOn.mono hs)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    ((hd.continuousOn_fderiv_of_isOpen P.open_source (by simp)).mono hs)
  let a := max A 0
  let b := max B 0
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  refine ⟨1 + a + (9*a*a+b),fun {f} hf α => ?_⟩
  have he := ((restrict_weak hf (tgt P)).comp le_rfl hP hi).representatives
  have hm := ae_mono (Measure.restrict_mono_set (volume : Measure X) hs)
  filter_upwards [ae_restrict_mem hk.measurableSet,he.1.filter_mono hm,he.2.filter_mono hm]
    with x hx h₁ h₂
  let d := ‖(length f ∘ P) x‖
  have hd₀ : ‖f (P x)‖ ≤ d := by
    unfold d length
    exact le_trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))) (Real.le_norm_self _)
  have hd₁ : ‖Graph.first ⊤ f (P x)‖ ≤ d := by
    rw [Weighted.Elliptic.first_norm]
    unfold d length
    exact le_trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))) (Real.le_norm_self _)
  have hd₂ : ‖hessian ⊤ f (P x)‖ ≤ d :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ ‖f (P x)‖ + ‖Weighted.gradient ⊤ f (P x)‖)).trans
      (Real.le_norm_self _)
  have hd' : 0 ≤ d := norm_nonneg _
  have hi₁ (i : Fin 3) : ‖fderiv ℝ P x (axis i)‖ ≤ a := by
    simpa only [Sobolev.norm_axis,mul_one] using (fderiv ℝ P x).le_of_opNorm_le
      ((hA x hx).trans (le_max_left A 0)) (axis i)
  have hi₂ (i j : Fin 3) : ‖fderiv ℝ (fderiv ℝ P) x (axis i) (axis j)‖ ≤ b := by
    have hh := (fderiv ℝ (fderiv ℝ P) x).le_of_opNorm_le ((hB x hx).trans
      (le_max_left B 0)) (axis i)
    simpa only [Sobolev.norm_axis,mul_one] using
      (fderiv ℝ (fderiv ℝ P) x (axis i)).le_of_opNorm_le hh (axis j)
  rcases order_two_cases (Weighted.mem_indices.mp α.property) with h|⟨i,h⟩|⟨i,j,h⟩
  · rw [h,Weighted.derivative_zero]
    exact hd₀.trans (le_mul_of_one_le_left hd' (by linarith [sq_nonneg a]))
  · rw [h,← first_axis,h₁,compFirst_apply]
    refine ((Graph.first ⊤ f (P x)).le_of_opNorm_le hd₁ _).trans ?_
    rw [mul_comm d]
    exact mul_le_mul_of_nonneg_right ((hi₁ i).trans (by linarith [sq_nonneg a])) hd'
  · rw [h,← second_axis,h₂,compSecond_apply]
    refine (norm_add_le _ _).trans ?_
    have hh := (pair_le f (P x) (fderiv ℝ P x (axis i)) (fderiv ℝ P x (axis j))).trans
      (show _ ≤ 9*a*a*d by gcongr; exact hi₁ _; exact hi₁ _)
    have hg := ((Graph.first ⊤ f (P x)).le_of_opNorm_le hd₁ _).trans
      (mul_le_mul_of_nonneg_left (hi₂ i j) hd')
    exact (add_le_add hh hg).trans (by change _ ≤ _ * d; nlinarith)

end Curvature.Graph.Labels.Compact
