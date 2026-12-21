import Curvature.Restart.WeightedData.Continuity.Jets
import Curvature.Restart.WeightedData.Continuity.Strong

/-!
# Strong convergence of the two deviation arrays

The limiting time may be either endpoint. At that time the tail
of the squared mass is known to be small. The increment estimate
controls the tails at all neighbouring times.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

variable {R r s : ℝ} {J : Set ℝ} {g k : ℝ → X → Mat}

def deviation (f : X → Mat) : X → Mat := fun x => f x - I

theorem deviation_smooth {f : X → Mat} (hf : ContDiffOn ℝ ∞ f (exterior R)) :
    ContDiffOn ℝ ∞ (deviation f) (exterior R) := hf.sub contDiffOn_const

private theorem fixed_sub (hg : Joint J R g) {v : X → Mat}
    (hv : ContDiffOn ℝ ∞ v (exterior R)) : Joint J R (fun t => g t - v) := by
  intro t ht x hx
  obtain ⟨G,U,ho,hm,hd,he⟩ := hg t ht x hx
  refine ⟨fun z => G z - v z.2,U ∩ Prod.snd ⁻¹' (exterior R : Set X),
    ho.inter ((exterior R).isOpen.preimage continuous_snd),⟨hm,hx⟩,
    (hd.mono inter_subset_left).sub (hv.comp contDiffOn_snd fun _ hz => hz.2),?_⟩
  intro z hz
  exact congrArg (· - v z.2) (he ⟨hz.1.1,hz.2⟩)

theorem square_joint (hg : Joint J R g) (hk : Joint J R k) :
    ContinuousOn (Function.uncurry (fun t => square (g t) (k t)))
      (J ×ˢ (exterior R : Set X)) := by
  have hw : ContinuousOn (fun z : ℝ × X => weight z.2) (J ×ˢ (exterior R : Set X)) :=
    (Weighted.weight_smooth.continuous.comp continuous_snd).continuousOn
  exact ((((hw.inv₀ (fun _ _ => (Weighted.weight_pos _).ne')).pow 2).mul
    (hg.continuous.norm.pow 2) |>.add ((D_joint hg 1).norm.pow 2)).add
    (((hw.pow 2).mul ((D_joint hg 2).norm.pow 2)).div_const 4)).add
    ((hk.continuous.norm.pow 2).add ((hw.pow 2).mul ((D_joint hk 1).norm.pow 2)))

theorem square_limit (hg : Joint J R g) (hk : Joint J R k) (hs : s ∈ J) (hr : R < r)
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hi : outer r (Wsq (g s) (k s)) < ⊤)
    (ht : ∀ L > r, ∀ t ∈ J, outer (2*L) (Wsq (g t) (k t)) ≤
      A * outer L (Wsq (g s) (k s)) + B * ENNReal.ofReal |t-s|) :
    Tendsto (fun t => outer r (square (deviation (g t) - deviation (g s)) (k t - k s)))
      (𝓝[J] s) (𝓝 0) := by
  have hu : Joint J R (fun t => deviation (g t)) :=
    fixed_sub hg (contDiffOn_const (c := I))
  have hs₁ := slice_smooth hu hs
  have hs₂ := slice_smooth hk hs
  have hsub : (exterior r : Set X) ⊆ exterior R := fun _ hx => hr.trans hx
  refine strong (w := fun t => Wsq (g t) (k t)) hs hr hA hB
    (fun t hJ => (continuous_Wsq (slice_smooth hg hJ) (slice_smooth hk hJ)).mono hsub) hi
    (square_joint (fixed_sub hu hs₁) (fixed_sub hk hs₂))
    (fun _ _ _ _ => square_nonneg ..) (fun _ hx => square_self hs₁ hs₂ hx) ?_ ht
  intro t hJ x hx
  have hy := hsub hx
  exact (square_sub (slice_smooth hu hJ) hs₁ (slice_smooth hk hJ) hs₂ hy).trans_eq
    (congrArg (2 * ·) (congrArg₂ (· + ·)
      (square_eq (slice_smooth hg hJ) (slice_smooth hk hJ) hy)
      (square_eq (slice_smooth hg hs) hs₂ hy)))

end Curvature.Restart.Exterior.Continuity
