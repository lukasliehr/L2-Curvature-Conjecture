import Curvature.Einstein.IterationSetting
import Curvature.Weighted.Special
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Cartesian arrays on an open spatial set

Items (1) and (2) of `st:wave-atlas:notation`. In a Sobolev norm
there is one square per multi-index and component. For an Lᵖ norm
of the atlas data the sum over components is outside the norm.
The integer-order norms are the full-domain norms of the local
Sobolev classes, including near the edge of an exterior.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.WaveAtlas

open Weighted (X Region LocalSobolev weightedNorm unweightedNorm vol factor degree weight)
open Einstein.Iteration (componentLp)

theorem ball_eq (r : ℝ) : (Weighted.ball r : Set X) = ball (0:X) r :=
  Set.ext fun _ => mem_ball_zero_iff.symm

theorem exterior_eq (R : ℝ) : (Weighted.exterior R : Set X) = (closedBall (0:X) R)ᶜ := by
  ext x
  simp only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le]
  rfl

theorem weight_metric (x : X) (α : Weighted.Index) :
    (degree α = 0 → factor (-1/2) α x = (weight x)⁻¹) ∧
    (degree α = 1 → factor (-1/2) α x = 1) ∧
    (degree α = 2 → factor (-1/2) α x = weight x) ∧
    (degree α = 3 → factor (-1/2) α x = weight x ^ 2) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> norm_num [factor,Weighted.exponent,h,Real.rpow_neg_one]

theorem weight_second (x : X) (α : Weighted.Index) :
    factor (-3/2) α x = weight x ^ degree α := by
  rw [factor,Weighted.exponent,show (degree α:ℝ) - -3/2 -3/2 = degree α by ring,
    Real.rpow_natCast]

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) {Ω : Region} {s : ℕ}
    {f g : X → E}

def lp (Ω : Region) (f : X → E) (p : ℝ≥0∞) := componentLp Ω (fun i => Weighted.coordinate b i ∘ f) p

theorem lp_sum (Ω : Region) (f : X → E) (p : ℝ≥0∞) :
    lp b Ω f p = ∑ i, eLpNorm (fun x => Weighted.coordinate b i (f x)) p (vol Ω) := rfl

theorem lp_top (Ω : Region) (f : X → E) :
    lp b Ω f ⊤ = ∑ i, essSup (fun x => ‖Weighted.coordinate b i (f x)‖ₑ) (vol Ω) :=
  Einstein.Iteration.componentLp_top ..

variable [FiniteDimensional ℝ E]

theorem weighted_sq (hf : LocalSobolev Ω s f) (δ : ℝ) :
    weightedNorm Ω s δ f ^ 2 =
      ∑ i, ∑ α : Weighted.JetIndex s, ∫⁻ x in (Ω : Set X),
        ENNReal.ofReal (weight x ^ (2 * Weighted.exponent δ α.val)) *
          ‖Weighted.derivative Ω α.val (fun y => Weighted.coordinate b i (f y)) x‖ₑ ^ 2 := by
  rw [Weighted.weightedNorm_sq,Weighted.normSq_coordinates b hf]
  exact Finset.sum_congr rfl fun _ _ => Weighted.normSq_eq_integral ..

theorem ordinary_sq (hf : LocalSobolev Ω s f) :
    unweightedNorm Ω s f ^ 2 =
      ∑ i, ∑ α : Weighted.JetIndex s, ∫⁻ x in (Ω : Set X),
        ‖Weighted.derivative Ω α.val (fun y => Weighted.coordinate b i (f y)) x‖ₑ ^ 2 := by
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq_coordinates b hf]
  exact Finset.sum_congr rfl fun _ _ => Weighted.unweightedSq_eq_integral ..

theorem norms_congr (hf : LocalSobolev Ω s f) (he : f =ᵐ[vol Ω] g) (δ : ℝ) (p : ℝ≥0∞) :
    weightedNorm Ω s δ f = weightedNorm Ω s δ g ∧
      unweightedNorm Ω s f = unweightedNorm Ω s g ∧ lp b Ω f p = lp b Ω g p := by
  refine ⟨hf.norm_congr he,hf.unweighted_congr he,
    Einstein.Iteration.componentLp_congr Ω p (fun i => ?_)⟩
  filter_upwards [he] with x hx
  exact congrArg (Weighted.coordinate b i) hx

end Curvature.WaveAtlas
