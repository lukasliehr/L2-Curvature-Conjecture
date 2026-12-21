import Curvature.Graph.Labels.Compact.Pull

/-!
# Fourth norm of a partition member on a compact overlap

The zero extension and the entire derivative arrays are taken
in the member's own coordinates. No metric is used when fixing
the constants for a compact subset of another coordinate chart.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels.Compact

open Weighted (LocalSobolev derivative hessian degree JetIndex Region vol)
open Weighted.Elliptic (CoreAtlas LocalScalar target transition)
open Sobolev (axis)


local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    {δ : ℝ} (A : CoreAtlas Y) {c : OpenPartialHomeomorph Y X} {K : Set X}

theorem piece_length (hd : δ ∈ Ico (-1/2:ℝ) 0) (hk : IsCompact K) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {u}, A.MemX δ u → ∀ q,
      MemLp (length (A.scalarPiece u q)) 4 (volume.restrict K) ∧
      eLpNorm (length (A.scalarPiece u q)) 4 (volume.restrict K) ≤ C * A.xNorm δ u := by
  obtain ⟨C,hC,H⟩ := A.piece_estimates hd
  let V := volume K ^ (1 / (4:ℝ))
  have hV : V < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hk.measure_lt_top.ne
  refine ⟨C * V + C + 1,by finiteness,fun {u} hu q => ?_⟩
  let f := A.scalarPiece u q
  obtain ⟨z,_,he,hz,hg⟩ := H hu.1 q
  have hf := A.scalarPiece_local hu.1.1 q
  have hm := hf.localL2.aestronglyMeasurable
  have hm₁ := (hf.of_le (by decide : 1 ≤ 2)).gradient_local.aestronglyMeasurable
  have hm₂ := hf.hessian_local.aestronglyMeasurable
  rw [Weighted.vol_top] at hm hm₁ hm₂
  have h₀ : eLpNorm f 4 (volume.restrict K) ≤ C * V * A.scalarNorm 2 δ u := by
    have hh : ∀ᵐ x ∂volume.restrict K, ‖f x‖ₑ ≤ C * A.scalarNorm 2 δ u := by
      filter_upwards [ae_restrict_of_ae he] with x hx
      change ‖A.scalarPiece u q x‖ₑ ≤ _
      rw [← hx]
      exact (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr
        (Real.one_le_rpow (Weighted.weight_ge_one x) (neg_nonneg.mpr hd.2.le)))).trans (hz x)
    refine (eLpNorm_le_of_ae_enorm_bound (p := 4) hh).trans_eq ?_
    rw [Measure.restrict_apply_univ,ENNReal.toReal_ofNat,smul_eq_mul,mul_right_comm]
    simp only [V,one_div]
  have h₁ := (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := K))).trans
    (hg 4 (by simp))
  have h₂ : eLpNorm (hessian ⊤ f) 4 (volume.restrict K) ≤ A.fourth u :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (Finset.single_le_sum
      (f := fun q => eLpNorm (hessian ⊤ (A.scalarPiece u q)) 4 volume)
      (fun _ _ => zero_le) (Finset.mem_univ _))
  have hn : eLpNorm (length f) 4 (volume.restrict K) ≤ (C * V + C + 1) * A.xNorm δ u := by
    have h := (eLpNorm_add_le (hm.norm.restrict.add hm₁.norm.restrict) hm₂.norm.restrict
      (by norm_num : (1:ℝ≥0∞) ≤ 4) (μ := volume.restrict K)).trans
        (add_le_add (eLpNorm_add_le hm.norm.restrict hm₁.norm.restrict (by norm_num)) le_rfl)
    rw [eLpNorm_norm,eLpNorm_norm,eLpNorm_norm] at h
    refine h.trans ((add_le_add (add_le_add h₀ h₁) h₂).trans ?_)
    rw [add_mul,add_mul,one_mul]
    exact add_le_add (add_le_add (mul_le_mul_right le_self_add _)
      (mul_le_mul_right le_self_add _)) le_add_self
  exact ⟨⟨(hm.norm.add hm₁.norm |>.add hm₂.norm).restrict,hn.trans_lt
    (ENNReal.mul_lt_top (by finiteness) (ENNReal.add_lt_top.mpr ⟨hu.1.2,hu.2⟩))⟩,hn⟩

theorem local_term {u : Y → ℝ} (hu : LocalScalar 2 u) (q : A.Index)
    (hc : c ∈ maximalAtlas I ∞ Y) :
    LocalSobolev (target c) 2 ((A.ζ q * u) ∘ c.symm) := by
  have hs : ContDiffOn ℝ ∞ (A.ζ q ∘ c.symm) (target c) :=
    contMDiffOn_iff_contDiffOn.mp ((A.smooth q).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hc))
  exact (hu c hc).mul_smooth hs

end Curvature.Graph.Labels.Compact
