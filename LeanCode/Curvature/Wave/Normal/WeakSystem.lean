import Curvature.Wave.Normal.Equivalence

/-!
# Equivalence of the normal wave equation and its first-order system

For `st:fd160-1:normal-system`. On open subsets of the slab interior a distribution u solves
`□u = f` exactly when `(u,∂_tu,D_xu)` solves the first-order system with source `(0,-ρf,0)`.
Multiplication by the positive density ρ is invertible on distributions.
-/

open Matrix Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology
noncomputable section

namespace Curvature.Wave.Normal

open LineDeriv (lineDerivOp_sum lineDerivOp_neg)
open Restart.Completed (mulDist deriv_comm leibniz smooth_partial)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Opens (Point 3)}

/-- The array `(u,∂_tu,D_xu)`. -/
def jet (u : 𝓓'(O, F)) (i : Fin 5) : 𝓓'(O, F) :=
  Fin.cases u (fun i => Fin.cases (∂_{direction (d := 3) 0} u)
    (fun j => ∂_{direction (d := 3) j.succ} u) i) i

namespace NormalMetric

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) (hO : (O : Set (Point 3)) ⊆ Ioo a b ×ˢ univ)
include hO

/-- The source `(0,-ρf,0)`. -/
def source (f : 𝓓'(O, F)) (i : Fin 5) : 𝓓'(O, F) :=
  Fin.cases 0 (fun i => Fin.cases (-mulDist (N.smooth_ρ' hO) f) (fun _ => 0) i) i

omit N in
theorem interior_part {p : Point 3} (hp : p ∈ O) : part a b (univ : Set (Point 3)) ∈ 𝓝 p := by
  rw [part,inter_univ]
  exact Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hO hp))
    (prod_mono Ioo_subset_Icc_self subset_rfl)

/-- The time partial on the interior. -/
theorem time_partial {p : Point 3} (hp : p ∈ O) :
    fderiv ℝ N.μ p (direction (d := 3) 0) = timeD a b N.μ p := by
  have h := N.smooth_μ
  rw [strip_part] at h
  rw [timeD_eq N.lt isOpen_univ (h.differentiableOn (by simp)) ⟨sub_strip hO hp,mem_univ _⟩,
    fderivWithin_of_mem_nhds (interior_part hO hp)]
  rfl

theorem space_partial (i j : Fin 3) {p : Point 3} (hp : p ∈ O) :
    fderiv ℝ (fun q => N.h q i j) p (direction i.succ) = dx (fun q => N.h q i j) i p := by
  have h := N.smooth_h i j
  rw [strip_part] at h
  rw [dx_eq isOpen_univ (h.differentiableOn (by simp)) ⟨sub_strip hO hp,mem_univ _⟩,
    fderivWithin_of_mem_nhds (interior_part hO hp)]
  rfl

/-- The row of P for `(u,∂_tu,D_xu)` is `-ρ□u`. -/
theorem row_P (u : 𝓓'(O, F)) :
    act (N.smoothOn hO).A₀ (fun j => ∂_{direction (d := 3) 0} (jet u j)) 1 +
      ∑ k : Fin 3, act ((N.smoothOn hO).A k) (fun j => ∂_{direction k.succ} (jet u j)) 1 +
      act (N.smoothOn hO).B (jet u) 1 = -(N.metricOn hO).divergence u := by
  let X (j : Fin 3) : 𝓓'(O, F) := ∂_{direction (d := 3) j.succ} u
  let P : 𝓓'(O, F) := ∂_{direction (d := 3) 0} u
  have h₀ : (∂_{direction (d := 3) 0} (mulDist (N.smooth_μ' hO) P) : 𝓓'(O, F)) =
      mulDist (N.smooth_time' hO) P + mulDist (N.smooth_μ' hO) (∂_{direction (d := 3) 0} P) := by
    rw [leibniz (N.smooth_μ' hO),mulDist_congr _ (N.smooth_time' hO)
      fun p hp => N.time_partial hO hp]
  have h₁ (i : Fin 3) : (∂_{direction (d := 3) i.succ}
      (∑ j : Fin 3, mulDist (N.smooth_h' hO i j) (X j)) : 𝓓'(O, F)) =
      ∑ j : Fin 3, (mulDist (smooth_partial (N.smooth_h' hO i j) (direction i.succ)) (X j) +
        mulDist (N.smooth_h' hO i j) (∂_{direction (d := 3) i.succ} (X j))) := by
    rw [lineDerivOp_sum]
    exact Finset.sum_congr rfl fun j _ => leibniz (N.smooth_h' hO i j) _ _
  have h₂ (j : Fin 3) : mulDist (N.smooth_divh' hO j) (X j) = ∑ i : Fin 3,
      mulDist (smooth_partial (N.smooth_h' hO i j) (direction i.succ)) (X j) :=
    mulDist_sum _ _ _ (fun p hp => Finset.sum_congr rfl fun i _ =>
      (N.space_partial hO i j hp).symm) _
  rw [N.divergence_eq hO u,(N.mass_rows hO _).2.1,(N.low_rows hO _).2.1,
    Finset.sum_congr rfl fun k _ => (N.flux_rows hO _ k).2.1]
  change mulDist (N.smooth_μ' hO) (∂_{direction (d := 3) 0} P) +
      ∑ k : Fin 3, -∑ j : Fin 3,
        mulDist (N.smooth_h' hO k j) (∂_{direction (d := 3) k.succ} (X j)) +
      (mulDist (N.smooth_time' hO) P - ∑ j : Fin 3, mulDist (N.smooth_divh' hO j) (X j)) =
    -(-(∂_{direction (d := 3) 0} (mulDist (N.smooth_μ' hO) P) : 𝓓'(O, F)) +
      ∑ i : Fin 3, ∂_{direction (d := 3) i.succ} (∑ j : Fin 3, mulDist (N.smooth_h' hO i j) (X j)))
  rw [h₀,Finset.sum_congr rfl fun i _ => h₁ i,Finset.sum_congr rfl fun j _ => h₂ j]
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun j i =>
    mulDist (smooth_partial (N.smooth_h' hO i j) (direction i.succ)) (X j))]
  abel

/-- The distributional equivalence in `st:fd160-1:normal-system`. -/
theorem system_iff (u f : 𝓓'(O, F)) :
    N.box hO u = f ↔ Weak (N.smoothOn hO) (jet u) (N.source hO f) := by
  have hr : N.box hO u = f ↔ -(N.metricOn hO).divergence u = -mulDist (N.smooth_ρ' hO) f := by
    have hd (T : 𝓓'(O, F)) : mulDist (N.metricOn hO).smooth_density T =
        mulDist (N.smooth_ρ' hO) T :=
      mulDist_congr _ _ (fun p hp => N.metric_density (sub_strip hO hp)) T
    constructor
    · intro h
      rw [← h,← hd]
      exact congrArg Neg.neg ((N.metricOn hO).density_box u).symm
    · intro h
      rw [box,MetricOn.box,neg_injective h,← hd,mulDist_mul]
      exact mulDist_one _ (fun p hp => inv_mul_cancel₀ ((N.metricOn hO).density_pos hp).ne') _
  have h₀ : act (N.smoothOn hO).A₀ (fun j => ∂_{direction (d := 3) 0} (jet u j)) 0 +
      ∑ k : Fin 3, act ((N.smoothOn hO).A k) (fun j => ∂_{direction k.succ} (jet u j)) 0 +
      act (N.smoothOn hO).B (jet u) 0 = 0 := by
    rw [(N.mass_rows hO _).1,(N.low_rows hO _).1,
      Finset.sum_eq_zero fun k _ => (N.flux_rows hO _ k).1,add_zero]
    exact add_neg_cancel _
  have h₂ (i : Fin 3) : act (N.smoothOn hO).A₀ (fun j => ∂_{direction (d := 3) 0} (jet u j))
        i.succ.succ + ∑ k : Fin 3, act ((N.smoothOn hO).A k)
          (fun j => ∂_{direction k.succ} (jet u j)) i.succ.succ +
      act (N.smoothOn hO).B (jet u) i.succ.succ = 0 := by
    rw [(N.mass_rows hO _).2.2 i,(N.low_rows hO _).2.2 i,
      Finset.sum_congr rfl fun k _ => (N.flux_rows hO _ k).2.2 i,add_zero,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    change mulDist (N.smooth_h' hO i k) (∂_{direction (d := 3) 0}
        (∂_{direction (d := 3) k.succ} u : 𝓓'(O, F))) + -mulDist (N.smooth_h' hO k i)
      (∂_{direction (d := 3) k.succ} (∂_{direction (d := 3) 0} u : 𝓓'(O, F))) = 0
    rw [deriv_comm (direction (d := 3) 0) (direction (d := 3) k.succ) u,
      mulDist_congr (N.smooth_h' hO i k) (N.smooth_h' hO k i)
        fun p hp => (N.h_symm (sub_strip hO hp)).apply k i]
    exact add_neg_cancel _
  rw [hr]
  constructor
  · intro h i
    refine Fin.cases h₀ (fun i => Fin.cases ?_ (fun j => h₂ j) i) i
    exact (N.row_P hO u).trans h
  · intro h
    exact (N.row_P hO u).symm.trans (h 1)

end NormalMetric
end Curvature.Wave.Normal
