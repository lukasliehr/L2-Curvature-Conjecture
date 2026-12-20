import Curvature.Fourier.Background.Parameter
import Curvature.Fourier.Background.Calculus
import Curvature.Optical.Background.Partials
import Curvature.Analysis.MixedProduct.Indices

/-!
# Iterated derivatives of parameter integrals

Part 1, Lemma 4.18 (`st:fe004-1:parameter-derivatives`). The directions
and multi-index convention agree with the weak derivatives. The majorant
may depend on the multi-index. No common bound or finite measure is needed.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Curvature.Fourier

open Sobolev Mixed

variable {Y B : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {d k : ℕ} {U : Set (Domain d)}

private theorem order_add (α : MultiIndex d) (i : Fin d) :
    (∑ j, (α + unitIndex i) j) = (∑ j, α j) + 1 := by
  simp [Pi.add_apply, Finset.sum_add_distrib, unitIndex, Pi.single_apply]

theorem parameter_derivatives (hU : IsOpen U)
    (G : MultiIndex d → Domain d → Y → B) (g : MultiIndex d → Y → ℝ)
    (hc : ∀ α, (∑ j, α j) ≤ k → ∀ y, ContinuousOn (fun x ↦ G α x y) U)
    (hm : ∀ α, (∑ j, α j) ≤ k → ∀ x ∈ U, StronglyMeasurable (G α x))
    (hd : ∀ α, (∑ j, α j) < k → ∀ y, ContDiffOn ℝ 1 (fun x ↦ G α x y) U)
    (he : ∀ α, (∑ j, α j) < k → ∀ i x, x ∈ U → ∀ y,
      fderiv ℝ (fun z ↦ G α z y) x (axis i) = G (α + unitIndex i) x y)
    (hg : ∀ α, (∑ j, α j) ≤ k → Integrable (g α) ν)
    (hb : ∀ α, (∑ j, α j) ≤ k → ∀ x ∈ U, ∀ y, ‖G α x y‖ ≤ g α y) :
    let H := fun α x ↦ ∫ y, G α x y ∂ν
    (∀ α, (∑ j, α j) ≤ k → ∀ x ∈ U, Integrable (G α x) ν) ∧
    ContDiffOn ℝ k (H 0) U ∧
    (∀ α, (∑ j, α j) ≤ k → EqOn (directional (coordinateDirections α) (H 0)) (H α) U) ∧
    (∀ α, (∑ j, α j) < k → ∀ x ∈ U, ∀ v, fderiv ℝ (H α) x v =
      ∑ i, v i • H (α + unitIndex i) x) := by
  intro H
  have hi (α) (hα : (∑ j, α j) ≤ k) (x) (hx : x ∈ U) : Integrable (G α x) ν :=
    (hg α hα).mono' (hm α hα x hx).aestronglyMeasurable (.of_forall (hb α hα x hx))
  have hc' (α) (hα : (∑ j, α j) ≤ k) : ContinuousOn (H α) U := by
    intro x hx
    refine tendsto_integral_filter_of_dominated_convergence (g α)
      (eventually_mem_nhdsWithin.mono fun z hz ↦ (hi α hα z hz).1)
      (eventually_mem_nhdsWithin.mono fun z hz ↦ .of_forall (hb α hα z hz))
      (hg α hα) (.of_forall fun y ↦ hc α hα y x hx)
  have hD (α) (hα : (∑ j, α j) < k) :
      ContDiffOn ℝ 1 (H α) U ∧ ∀ x ∈ U, ∀ v, fderiv ℝ (H α) x v =
        ∑ i, v i • H (α + unitIndex i) x := by
    have hnext (i : Fin d) : (∑ j, (α + unitIndex i) j) ≤ k := by
      rwa [order_add]
    apply Optical.coordinate_partials (A := fun i ↦ H (α + unitIndex i)) hU
      (fun i ↦ hc' _ (hnext i))
    intro i x hx
    have hpart (z) (hz : z ∈ U) : partialValue (G α) (axis i) z = G (α + unitIndex i) z :=
      funext (he α hα i z hz)
    have hbound : ∀ᵐ y ∂ν, ∀ z ∈ U,
        ‖partialValue (G α) (axis i) z y‖ ≤ g (α + unitIndex i) y := by
      refine .of_forall fun y z hz ↦ ?_
      rw [hpart z hz]
      exact hb _ (hnext i) z hz y
    have h := (parameter_integral hU (axis i) (hd α hα) (hi α hα.le)
      (hg _ (hnext i)) hbound).2.1 x hx
    rw [hpart x hx] at h
    exact h
  have hreg (n : ℕ) (α : MultiIndex d) (hα : (∑ j, α j) + n ≤ k) :
      ContDiffOn ℝ n (H α) U := by
    induction n generalizing α with
    | zero => simpa [contDiffOn_zero] using hc' α (by simpa using hα)
    | succ n ih =>
      have h := hD α (by omega)
      refine higher_regularity hU (h.1.differentiableOn one_ne_zero) fun v ↦ ?_
      refine (finite_combinations (H := fun i ↦ H (α + unitIndex i)) Finset.univ
        (fun i ↦ v i) (fun i _ ↦ ih _ ?_)).congr (fun x hx ↦ h.2 x hx v)
      rw [order_add]
      omega
  have hzero := hreg k 0 (by simp)
  refine ⟨hi, hzero, ?_, fun α hα ↦ (hD α hα).2⟩
  intro α
  induction α using index_induction with
  | base =>
    intro _
    rw [coordinateDirections_zero, directional]
    exact fun _ _ ↦ rfl
  | step α i ih =>
    intro hα x hx
    have hperm : (coordinateDirections (α + unitIndex i)).Perm (axis i :: coordinateDirections α) := by
      simpa only [word, axis, List.map_flatMap, List.map_replicate, List.map_cons,
        coordinateDirections] using (word_add_perm α i).map axis
    have hn : (coordinateDirections (α + unitIndex i)).length ≤ k := by simpa
    rw [order_add] at hα
    rw [directional_perm hU hzero hn hperm hx, directional]
    dsimp only
    rw [((ih (by omega)).eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq, (hD α hα).2 x hx]
    simp [axis]

end Curvature.Fourier
