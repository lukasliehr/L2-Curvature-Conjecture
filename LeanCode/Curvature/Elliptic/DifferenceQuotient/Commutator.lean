import Curvature.Elliptic.DifferenceQuotient.SmoothConvergence

/-!
# Strong L² convergence of the divergence commutator

Step 1 of `st:cz-b:difference-quotient`. Approximate in the restricted measure
by a single smooth field chosen independently of the mollifier scale.
Then let that scale tend to zero.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient
open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {x : Domain d}
    {q : Domain d → Coefficient d} {G : Domain d → Domain d}
    (ρ : Mollifier (Domain d)) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)

private theorem approx_field (hA : IsCompact A) (hg : MemLp G 2 (volume.restrict A))
    {C η : ℝ≥0∞} (hc : C ≠ ⊤) (hη : 0 < η) :
    ∃ W : Domain d → Domain d, ContDiff ℝ ∞ W ∧ MemLp W 2 (volume.restrict A) ∧
      C * eLpNorm (G-W) 2 (volume.restrict A) < η := by
  have ht₀ := ENNReal.Tendsto.const_mul (a := C)
    (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) (.inr hc)
  rw [ENNReal.ofReal_zero, mul_zero] at ht₀
  obtain ⟨m,hm⟩ := (ht₀.eventually (gt_mem_nhds hη)).exists
  let r : ℝ := 1 / ((m : ℝ) + 1)
  have he : C * ENNReal.ofReal r < η := hm
  obtain ⟨W,-,hW,hd⟩ := hg.exist_eLpNorm_sub_le (by simp) (by norm_num)
    (show 0 < r by unfold r; positivity)
  have hw : MemLp W 2 (volume.restrict A) :=
    memLp_two_of_continuousOn hW.continuous.continuousOn (Subset.refl A) hA
  exact ⟨W,hW,hw,(mul_le_mul_right hd C).trans_lt he⟩

private theorem commutator_approx {L : ℝ} (hL : 0 ≤ L)
    (hK : IsCompact K) (hA : IsCompact A) (hk : K ⊆ A) (hs : A ⊆ Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) (hb : ∀ z ∈ A, ∀ v, ‖fderiv ℝ q z v‖ ≤ L * ‖v‖)
    (hg : MemLp G 2 (volume.restrict A)) {W : Domain d → Domain d}
    (hw : MemLp W 2 (volume.restrict A)) (n : ℕ)
    (hr : ∀ x ∈ K, closedBall x (ε n * ρ.radius) ⊆ interior A) :
    eLpNorm (commutator ρ hε A q G n) 2 (volume.restrict K) ≤
      (ENNReal.ofReal (d * L) * eLpNorm (majorant ρ) 1 volume) *
        eLpNorm (G-W) 2 (volume.restrict A) +
        eLpNorm (commutator ρ hε A q W n) 2 (volume.restrict K) := by
  let R := fun V => commutator ρ hε A q V n
  have h₁ := commutator_bound ρ hε hL hq hK hA hs hb (hg.sub hw) n
    (fun x hx => (hr x hx).trans interior_subset)
  have hm' {V : Domain d → Domain d} (hv : MemLp V 2 (volume.restrict A)) :
      AEStronglyMeasurable (R V) (volume.restrict K) :=
    ((commutator_smooth ρ hε hq hA hs hv n).continuousOn.mono
      (hk.trans hs)).aestronglyMeasurable hK.measurableSet
  have heq : R G =ᵐ[volume.restrict K] R (G-W) + R W := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Pi.add_apply, show R (G-W) x = (R G - R W) x from
      commutator_sub ρ hε hq hA hs hg hw n (hs (hk hx)), Pi.sub_apply, sub_add_cancel]
  rw [eLpNorm_congr_ae heq]
  exact (eLpNorm_add_le (hm' (hg.sub hw)) (hm' hw) (by norm_num)).trans (add_le_add h₁ le_rfl)

theorem commutator_tendsto {L : ℝ} (hL : 0 ≤ L)
    (hK : IsCompact K) (hA : IsCompact A) (hk : K ⊆ A) (hs : A ⊆ Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) (hb : ∀ z ∈ A, ∀ v, ‖fderiv ℝ q z v‖ ≤ L * ‖v‖)
    (hg : MemLp G 2 (volume.restrict A)) (ht : Tendsto ε atTop (𝓝 0))
    (hr : ∀ n, ∀ x ∈ K, closedBall x (ε n * ρ.radius) ⊆ interior A) :
    Tendsto (fun n => eLpNorm (commutator ρ hε A q G n) 2 (volume.restrict K)) atTop (𝓝 0) := by
  let C := ENNReal.ofReal (d * L) * eLpNorm (majorant ρ) 1 volume
  have hc : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memLp_one_iff_integrable.mpr (majorant_integrable ρ)).2.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨W,hW,hw,he⟩ := approx_field hA hg hc hη
  have hl := tendsto_const_nhds (x := C * eLpNorm (G-W) 2 (volume.restrict A)) |>.add
    (smooth_commutator ρ hε hK hA hk hs hq hW ht hr)
  rw [add_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds he)] with n hn
  exact (commutator_approx ρ hε hL hK hA hk hs hq hb hg hw n (hr n)).trans (le_of_lt hn)

end Curvature.Elliptic.DifferenceQuotient
