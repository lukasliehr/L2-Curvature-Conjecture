import Curvature.Green.Capacity.Core.Estimates

/-!
# Local L² control by homogeneous energy

Part 3, Lemma `st:green:core-capacity`. The finite chain exists
by `AEEnds.chain_for`. For any such chain, estimate the first mean
on the Euclidean annulus, then add it back on the prescribed compact
set. The compact set itself may have zero measure.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green
open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (tests smooth)
open Capacity
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {N : ℕ} {R₀ Λ : ℝ} (A : AEEnds hg N R₀ Λ) (u : tests M)
    {ι : Type*} [Fintype ι] (P : Chain g ι)

private theorem center_arithmetic {c d L : ℝ} (hr : 0 < R₀) (hΛ : 1 ≤ Λ)
    (hd : 0 ≤ d) (hp : 0 ≤ L)
    (hc : |c| * √(volume.real (ringSet R₀)) ≤
      √(2 * R R₀) * (Λ^(5/4:ℝ) * d) + Λ^(3/4:ℝ) * (L*d)) :
    √(4*π*(R R₀)^2) * |c| ≤ centerCost R₀ Λ L * d := by
  have hh : √2 * √(4 * π * (R R₀)^2) ≤ √(volume.real (ringSet R₀)) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt ((show 2 * (4*π*(R R₀)^2) = 8*π*(R R₀)^2 by ring).trans_le
      (ring_lower hr))
  have hl := Real.rpow_nonneg (zero_le_one.trans hΛ) (3/4:ℝ)
  have he : Λ^(3/4:ℝ) * (L*d) ≤ √2 * (traceCost R₀ Λ * (L+1)) * d := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hd
    rw [mul_left_comm]
    refine mul_le_mul (traceCost_lower hr hΛ) ?_ hp ?_
    · exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_left
        (by positivity) (Real.one_le_sqrt.mpr (by norm_num)))
    · exact hl.trans (traceCost_lower hr hΛ)
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans ?_
  rw [mul_comm _ |c|]
  refine hc.trans ((add_le_add le_rfl he).trans_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),centerCost]
  ring

namespace AEEnds

theorem center_bound (hs : A.band ⊆ P.region) :
    √(4 * π * (R R₀)^2) * |(P.patch P.first).mean u.val| ≤
      centerCost R₀ Λ (P.cost hg) * gradientSize hg u := by
  let c := (P.patch P.first).mean u.val
  let f := A.read u A.distinguished
  let μ := volume.restrict (ringSet R₀)
  have hm : AEStronglyMeasurable f μ :=
    ((A.read_continuous u).mono annulus_sub).aestronglyMeasurable annulus_open.measurableSet
  have hc : f - (f - fun _ => c) = (fun _ => c) := by
    funext x
    simp
  have he := (eLpNorm_sub_le hm (hm.sub aestronglyMeasurable_const)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add (A.ring_size u) (A.ring_centered u P hs))
  have hl := zero_lt_one.trans_le A.one
  have hd : 0 ≤ gradientSize hg u := ENNReal.toReal_nonneg
  have hp := P.cost_nonneg hg
  rw [hc,const_two (ring_finite R₀),← ENNReal.ofReal_add (by positivity) (by positivity)] at he
  exact center_arithmetic A.radius A.one hd hp ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he)

theorem core_capacity {K : Set M} (hk : IsCompact K) (hs : K ∪ closure A.band ⊆ P.region) :
    eLpNorm u.val 2 ((volumeMeasure hg).restrict K) ≤
      ENNReal.ofReal (coreCost R₀ Λ (P.cost hg) ((volumeMeasure hg).real K)) *
        eLpNorm (hg.differentialNorm u.val) 2 (volumeMeasure hg) := by
  let c := (P.patch P.first).mean u.val
  let m := (volumeMeasure hg).real K
  let D := gradientSize hg u
  have hd : 0 ≤ D := ENNReal.toReal_nonneg
  have hr : 0 < R R₀ := by unfold R; linarith [A.radius]
  have hp := P.cost_nonneg hg
  have ht := centerCost_nonneg A.radius A.one hp
  have hK := (volume_properties hg).2.2.1 _ hk
  have hc := A.center_bound u P (subset_closure.trans (subset_union_right.trans hs))
  have he : |c| * √m ≤ √m / √(4 * π * (R R₀)^2) * centerCost R₀ Λ (P.cost hg) * D := by
    have h := (le_div_iff₀' (by positivity : 0 < √(4 * π * (R R₀)^2))).mpr hc
    exact (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg m)).trans_eq (by unfold D; ring)
  have heq : u.val = (fun x => u.val x - c) + (fun _ => c) := by
    funext x
    simp
  conv_lhs => rw [heq]
  refine (eLpNorm_add_le ((smooth u).continuous.sub continuous_const).aestronglyMeasurable
    aestronglyMeasurable_const (by norm_num)).trans ?_
  rw [const_two hK,← gradientSize_eq,← ENNReal.ofReal_mul (coreCost_nonneg A.radius A.one hp _),
    coreCost,add_mul,ENNReal.ofReal_add (mul_nonneg hp hd) (by positivity)]
  exact add_le_add (P.centered hg u (subset_union_left.trans hs)) (ENNReal.ofReal_le_ofReal he)

end AEEnds
end Curvature.Green
