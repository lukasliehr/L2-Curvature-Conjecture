import Curvature.Angular.Forms

/-!
# Finite cap weights and the separation mask

Lemma 90.31 (`st:fd136-3:cross-mask`). Both orders of every separated
pair are summed. No assumption is made that any pair is separated.
-/

open Filter MeasureTheory Metric Finset

noncomputable section

namespace Curvature.Angular

/-- Distances on the sphere are Euclidean chords. -/
theorem chord_dist (z w : Sphere) : chord (z, w) = dist z w := by
  rw [Subtype.dist_eq, dist_eq_norm]
  rfl

/-- The partition and support conditions are only imposed on the listed centres. -/
structure CapWeights (Γ : Finset Sphere) (ρ c : ℝ) (η : Sphere → Sphere → ℝ) : Prop where
  measurable : ∀ i ∈ Γ, Measurable (η i)
  nonneg : ∀ i ∈ Γ, ∀ z, 0 ≤ η i z
  total : ∀ z, ∑ i ∈ Γ, η i z = 1
  support : ∀ i ∈ Γ, ∀ z, η i z ≠ 0 → dist z i ≤ c * ρ

/-- The original sum on the two label spheres, before the change of variables. -/
def separatedMask (Γ : Finset Sphere) (ρ r : ℝ) (η : Sphere → Sphere → ℝ)
    (p : Sphere × Sphere) : ℝ :=
  ∑ i ∈ Γ, ∑ j ∈ Γ, if r * ρ ≤ dist i j then η i p.1 * η j p.2 else 0

variable {Γ : Finset Sphere} {ρ c r : ℝ} {η : Sphere → Sphere → ℝ}

theorem separatedMask_swap (Γ : Finset Sphere) (ρ r : ℝ) (η : Sphere → Sphere → ℝ)
    (p : Sphere × Sphere) : separatedMask Γ ρ r η p = separatedMask Γ ρ r η p.swap := by
  unfold separatedMask
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, dist_comm i j, mul_comm]

namespace CapWeights

theorem measurable_mask (h : CapWeights Γ ρ c η) (r : ℝ) :
    Measurable (separatedMask Γ ρ r η) := by
  unfold separatedMask
  refine Finset.measurable_fun_sum _ fun i hi => Finset.measurable_fun_sum _ fun j hj => ?_
  split
  · exact ((h.measurable i hi).comp measurable_fst).mul ((h.measurable j hj).comp measurable_snd)
  · exact measurable_const

theorem total_prod (h : CapWeights Γ ρ c η) (z w : Sphere) :
    (∑ i ∈ Γ, ∑ j ∈ Γ, η i z * η j w) = 1 := by
  simp_rw [← mul_sum, h.total, mul_one, h.total]

theorem mask_mem (h : CapWeights Γ ρ c η) (r : ℝ) (p : Sphere × Sphere) :
    separatedMask Γ ρ r η p ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    split
    · exact mul_nonneg (h.nonneg i hi _) (h.nonneg j hj _)
    · exact le_rfl
  · rw [← h.total_prod p.1 p.2]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (h.nonneg i hi _) (h.nonneg j hj _)

theorem mask_near (h : CapWeights Γ ρ c η) {z w : Sphere}
    (hd : dist z w < (r - 2 * c) * ρ) : separatedMask Γ ρ r η (z, w) = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  split
  · rename_i hsep
    by_contra hn
    obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hn
    have hzi := h.support i hi z hl
    have hwj := h.support j hj w hr
    rw [dist_comm z i] at hzi
    linarith only [hsep, hd, hzi, hwj, dist_triangle i z j, dist_triangle z w j]
  · rfl

theorem mask_far (h : CapWeights Γ ρ c η) {z w : Sphere}
    (hd : (r + 2 * c) * ρ < dist z w) : separatedMask Γ ρ r η (z, w) = 1 := by
  rw [← h.total_prod z w]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  split
  · rfl
  · rename_i hsep
    symm
    by_contra hn
    obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hn
    have hzi := h.support i hi z hl
    have hwj := h.support j hj w hr
    rw [dist_comm w j] at hwj
    linarith only [not_le.mp hsep, hd, hzi, hwj, dist_triangle z i w, dist_triangle i j w]

/-- Restrict centres only when evaluating on the indicated square of points.
The subset may be arbitrary and the weights need not stay a partition elsewhere. -/
theorem mask_restrict (h : CapWeights Γ ρ c η) (r : ℝ) (Ω : Set Sphere)
    [DecidablePred fun i => (closedBall i (c * ρ) ∩ Ω).Nonempty]
    {z w : Sphere} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    separatedMask (Γ.filter (fun i => (closedBall i (c * ρ) ∩ Ω).Nonempty)) ρ r η (z, w) =
      separatedMask Γ ρ r η (z, w) := by
  let G := Γ.filter (fun i => (closedBall i (c * ρ) ∩ Ω).Nonempty)
  have incl : G ⊆ Γ := filter_subset _ _
  have mem {i x : Sphere} (hi : i ∈ Γ) (hx : x ∈ Ω) (hn : η i x ≠ 0) : i ∈ G :=
    mem_filter.mpr ⟨hi, x, mem_closedBall.mpr (h.support i hi x hn), hx⟩
  let a := fun i j => if r * ρ ≤ dist i j then η i z * η j w else 0
  calc
    _ = ∑ i ∈ G, ∑ j ∈ Γ, a i j := by
      refine sum_congr rfl fun i _ => sum_subset incl fun j hj hn => ?_
      have he : η j w = 0 := by_contra fun hne => hn (mem hj hw hne)
      simp [he]
    _ = _ := by
      refine sum_subset incl fun i hi hn => sum_eq_zero fun j _ => ?_
      have he : η i z = 0 := by_contra fun hne => hn (mem hi hz hne)
      simp [a, he]

end CapWeights
end Curvature.Angular
