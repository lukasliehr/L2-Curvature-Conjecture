import Curvature.DivCurl.Recovery.Current.Slots
import Curvature.Tensor.Derivative.Metric

/-!
# Differentiating the current's contractions

Step 3 of `st:a21-intrinsic-recovery:bounds`. Reordering slots is
parallel by the component derivative in a moving basis. Each trace
commutes with covariant differentiation by metric compatibility.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.Recovery.Current

open Tensor Tensor.WeightedContractions

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι] [DecidableEq ι]
    {g : BilinearField 𝓘(ℝ, E) M} {b : Basis ι ℝ E} {U : Set M} {p : M}
    {m r n : ℕ}

local notation "I₀" => 𝓘(ℝ, E)

local instance tangentFinite (p : M) : FiniteDimensional ℝ (TangentSpace I₀ p) :=
  tangent_finite I₀ p

theorem regular_difference (s : Fin (n+1)) {T : Field E M 0 (n+1+(n+2))}
    (hT : RegularOn b ∞ T U) :
    RegularOn b ∞ (fun q => difference s (T q)) U := by
  intro χ hχ I J
  have hi : I = Fin.elim0 := Subsingleton.elim _ _
  subst I
  refine ((hT χ hχ Fin.elim0 (J ∘ (order s false).symm)).sub
    (hT χ hχ Fin.elim0 (J ∘ (order s true).symm))).congr ?_
  intro x hx
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hx.1
  simp only [inChart_apply b hχ hq,difference,map_sub,Pi.sub_apply,permute_components]

theorem covAlong_difference (hg : SmoothMetric I₀ g) (X : TangentField E M)
    (s : Fin (n+1)) {T : Field E M 0 (n+1+(n+2))}
    (ho : IsOpen U) (hp : p ∈ U) (hT : RegularOn b ∞ T U) :
    covAlong b hg X (fun q => difference s (T q)) p =
      difference s (covAlong b hg X T p) := by
  apply (components (preferred b p) _ _).injective
  funext ij
  obtain ⟨I,J⟩ := ij
  have hi : I = Fin.elim0 := Subsingleton.elim _ _
  subst I
  rw [difference,map_sub,Pi.sub_apply,permute_components,permute_components]
  have h := (moving_derivative hg X ho hp hT Fin.elim0 (J ∘ (order s false).symm)).sub
    (moving_derivative hg X ho hp hT Fin.elim0 (J ∘ (order s true).symm))
  refine (moving_derivative hg X ho hp (regular_difference s hT) Fin.elim0 J).unique
    (h.congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis b g X ho hp] with t ht
  obtain ⟨q, _, B, _, he⟩ := ht
  simp only [Pi.sub_apply, he, difference, map_sub, permute_components]

theorem regular_traces (hg : SmoothMetric I₀ g)
    {T : Field E M 0 (pairedRank m r)} (hT : RegularOn b ∞ T U) :
    RegularOn b ∞ (fun q => traces (hg.flat q) r m (T q)) U := by
  induction m with
  | zero => exact hT
  | succ m ih =>
    have ht : RegularOn b ∞ (fun q => tracePair (hg.flat q) (T q)) U :=
      (hg.smooth_raiseSlot b (0 : Fin 1) (0 : Fin (pairedRank m r + 1)).succ hT).contract 0 0
    exact ih ht

theorem covAlong_traces (hg : SmoothMetric I₀ g) (X : TangentField E M)
    {T : Field E M 0 (pairedRank m r)}
    (ho : IsOpen U) (hp : p ∈ U) (hT : RegularOn b ∞ T U) :
    covAlong b hg X (fun q => traces (hg.flat q) r m (T q)) p =
      traces (hg.flat p) r m (covAlong b hg X T p) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let j := (0 : Fin (pairedRank m r + 1)).succ
    let A := (hg.lowerSlot (0 : Fin 1) j).symm T
    have ha : RegularOn b ∞ A U := hg.smooth_raiseSlot b 0 j hT
    have ht : RegularOn b ∞ (fun q => tracePair (hg.flat q) (T q)) U := ha.contract 0 0
    simp only [traces,ih ht]
    have h := covAlong_contract hg X ho hp ha 0 0
    unfold A at h
    rw [covAlong_raiseSlot hg X ho hp hT] at h
    exact congrArg (traces (hg.flat p) r m) h

theorem regular_combine (hg : SmoothMetric I₀ g)
    (s : Fin (n+1)) {T : Field E M 0 (n+1+(n+2))}
    (hT : RegularOn b ∞ T U) :
    RegularOn b ∞ (fun q => combine (hg.flat q) s (T q)) U :=
  hg.smooth_raiseSlot b 0 0 (regular_traces hg (regular_difference s hT))

theorem covAlong_combine (hg : SmoothMetric I₀ g) (X : TangentField E M)
    (s : Fin (n+1)) {T : Field E M 0 (n+1+(n+2))}
    (ho : IsOpen U) (hp : p ∈ U) (hT : RegularOn b ∞ T U) :
    covAlong b hg X (fun q => combine (hg.flat q) s (T q)) p =
      combine (hg.flat p) s (covAlong b hg X T p) := by
  have h := covAlong_raiseSlot hg X ho hp (regular_traces hg (regular_difference s hT)) 0 0
  rw [covAlong_traces hg X ho hp (regular_difference s hT), covAlong_difference hg X s ho hp hT] at h
  exact h

end Curvature.DivCurl.Recovery.Current
