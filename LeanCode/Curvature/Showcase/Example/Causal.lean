import Curvature.Showcase.Example.Flat

/-!
# Causal curves of Minkowski space

A causal curve `t ↦ (t, x t)` of Minkowski space has one-sided derivatives of length at most one.
So `x` is Lipschitz with the constant one, and it has limits at both ends of its time interval.
-/

open Set Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {x : ℝ → E3} {a b : ℝ}
  (h : CausalOn (fun _ _ => 1) (fun _ => flatMetric) x (Ioo a b))

include h

theorem causal_continuousAt {t : ℝ} (ht : t ∈ Ioo a b) : ContinuousAt x t := by
  obtain ⟨⟨ε, hε, hl, hr⟩, -⟩ := h t ht
  refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
  · exact (hl.continuousOn t ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE (by linarith))
  · exact (hr.continuousOn t ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE (by linarith))

/-- The speed is at most one wherever the curve is differentiable. -/
theorem causal_deriv {t : ℝ} (ht : t ∈ Ioo a b) : ‖deriv x t‖ ≤ 1 := by
  by_cases hx : DifferentiableAt ℝ x t
  · have hn := (h t ht).2 hx.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at hn
    change inner ℝ (deriv x t) (deriv x t) ≤ 1 ^ 2 at hn
    rw [real_inner_self_eq_norm_sq] at hn
    exact le_of_sq_le_sq hn zero_le_one
  · rw [deriv_zero_of_not_differentiableAt hx, norm_zero]
    exact zero_le_one

/-- The right derivative exists at every time and has length at most one. -/
theorem causal_right_deriv {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ v, HasDerivWithinAt x v (Ici t) t ∧ ‖v‖ ≤ 1 := by
  obtain ⟨⟨ε, hε, -, hr⟩, -⟩ := h t ht
  have hc : ContDiffOn ℝ 1 x (Icc t (t + ε)) := contMDiffOn_iff_contDiffOn.mp hr
  have hm : t ∈ Icc t (t + ε) := ⟨le_rfl, by linarith⟩
  have hu : UniqueDiffOn ℝ (Icc t (t + ε)) := uniqueDiffOn_Icc (by linarith)
  refine ⟨derivWithin x (Icc t (t + ε)) t, (hc.differentiableOn_one t hm).hasDerivWithinAt
    |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith)), ?_⟩
  have hl : Tendsto (derivWithin x (Icc t (t + ε))) (𝓝[>] t)
      (𝓝 (derivWithin x (Icc t (t + ε)) t)) :=
    (hc.continuousOn_derivWithin hu le_rfl t hm).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT (by linarith)) Ioo_subset_Icc_self))
  refine le_of_tendsto hl.norm ?_
  filter_upwards [Ioo_mem_nhdsGT (show t < t + ε by linarith), Ioo_mem_nhdsGT ht.2] with s hs hb
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  exact causal_deriv h ⟨ht.1.trans hb.1, hb.2⟩

theorem causal_lipschitz : LipschitzOnWith 1 x (Ioo a b) := by
  choose! v hv hn using fun t (ht : t ∈ Ioo a b) => causal_right_deriv h ht
  have hle (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      ‖x t - x s‖ ≤ 1 * (t - s) := by
    have hI : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
    exact norm_image_sub_le_of_norm_deriv_right_le_segment
      (fun r hr => (causal_continuousAt h (hI hr)).continuousWithinAt)
      (fun r hr => hv r (hI (Ico_subset_Icc_self hr)))
      (fun r hr => hn r (hI (Ico_subset_Icc_self hr))) t (right_mem_Icc.mpr hst)
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [NNReal.coe_one, _root_.dist_eq_norm, Real.dist_eq]
  rcases le_total s t with hst | hst
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle s t hs ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle t s ht hs hst

/-- A causal curve of Minkowski space has limits at both ends of its time interval. -/
theorem causal_limits (hab : a < b) :
    (∃ p, Tendsto x (𝓝[>] a) (𝓝 p)) ∧ ∃ p, Tendsto x (𝓝[<] b) (𝓝 p) := by
  have hc := (causal_lipschitz h).uniformContinuousOn
  exact ⟨cauchy_map_iff_exists_tendsto.mp ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hc
      (le_principal_iff.mpr (Ioo_mem_nhdsGT hab))),
    cauchy_map_iff_exists_tendsto.mp ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hc
      (le_principal_iff.mpr (Ioo_mem_nhdsLT hab)))⟩

end Curvature.Showcase
