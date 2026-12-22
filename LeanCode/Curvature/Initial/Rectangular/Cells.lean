import Curvature.Initial.Rectangular.Domain

/-!
# Masked rectangular coefficients

For Lemma 62.12 (`st:initial-dd:near-supply:series`) clip a coefficient
to zero if its upper corner is outside the disk. Otherwise every
evaluation used to form it lies in the prescribed closed domain.
Measurability in x is required only for values in that domain.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.Rectangular

open FIO (X)
set_option maxHeartbeats 480000

abbrev Cell (n : ℕ) := Orthant × Triple n

variable {l L R A : ℝ} {n : ℕ} {u : Point} {f : X → Point → ℂ}

def active (l L R : ℝ) (n : ℕ) (c : Cell n) : Set Point :=
  {u | quadrant u = c.1 ∧ c.2.1.val ≤ last L n (u.1-l) ∧
    c.2.2.1.val ≤ last R n |u.2 0| ∧ c.2.2.2.val ≤ last R n |u.2 1|}

def value (l L R : ℝ) (n : ℕ) (c : Cell n) (f : Point → ℂ) : ℂ :=
  mixed (grid l L n c.2.1.val) (grid 0 (orient c.1.1 R) n c.2.2.1.val)
    (grid 0 (orient c.1.2 R) n c.2.2.2.val) (fun r y z => f (point r y z))

def upper (l L R : ℝ) (n : ℕ) (c : Cell n) :=
  corner l L R n c.1 c.2.1.val c.2.2.1.val c.2.2.2.val

open scoped Classical in
def coeff (l L R : ℝ) (f : X → Point → ℂ) (n : ℕ) (c : Cell n) (x : X) :=
  if upper l L R n c ∈ box l L R then value l L R n c (f x) else 0

def mass (l L R A : ℝ) (n : ℕ) (c : Cell n) : ℝ :=
  A * (grid l L n c.2.1.val).weight * (grid 0 (orient c.1.1 R) n c.2.2.1.val).weight *
    (grid 0 (orient c.1.2 R) n c.2.2.2.val).weight

theorem active_measurable (l L R : ℝ) (n : ℕ) (c : Cell n) :
    MeasurableSet (active l L R n c) := by
  have hm (i : Fin 2) : Measurable (fun u : Point => u.2 i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).measurable
  have hq : Measurable quadrant :=
    (side_measurable.comp (hm 0)).prodMk (side_measurable.comp (hm 1))
  have hr : Measurable (fun u : Point => last L n (u.1-l)) :=
    (last_measurable L n).comp (measurable_fst.sub measurable_const)
  have he (i) : Measurable (fun u : Point => last R n |u.2 i|) :=
    (last_measurable R n).comp (continuous_abs.measurable.comp (hm i))
  exact (hq (measurableSet_singleton c.1)).inter
    ((measurableSet_le measurable_const hr).inter
      ((measurableSet_le measurable_const (he 0)).inter (measurableSet_le measurable_const (he 1))))

private theorem act_measurable (E : Edge) {v : X → ℝ → ℂ}
    (hv : ∀ t ∈ E.interval, Measurable (fun x => v x t)) :
    Measurable (fun x => E.act (v x)) := by
  by_cases he : E.active
  · simp only [Edge.act,he,if_true]
    exact (hv _ E.stop_mem).sub (hv _ E.start_mem)
  · simp only [Edge.act,he]
    exact hv _ E.stop_mem

theorem coeff_measurable (hL : 0 < L)
    (hf : ∀ y ∈ box l L R, Measurable (fun x => f x y)) (n : ℕ) (c : Cell n) :
    Measurable (coeff l L R f n c) := by
  by_cases hu : upper l L R n c ∈ box l L R
  · unfold coeff
    simp only [if_pos hu,value,mixed]
    refine act_measurable _ fun z hz => act_measurable _ fun y hy =>
      act_measurable _ fun r hr => ?_
    exact hf _ (rectangle_in_box hL hu r hr y hy z hz)
  · unfold coeff
    simp only [if_neg hu]
    exact measurable_const

theorem coeff_le (hL : 0 < L) (hR : 0 < R) (hA : 0 ≤ A)
    (hd : ∀ x, Nonempty (Bounds l L R A (f x))) (n : ℕ) (c : Cell n) (x : X) :
    ‖coeff l L R f n c x‖ ≤ mass l L R A n c := by
  obtain ⟨hb⟩ := hd x
  rw [coeff]
  split
  · rename_i hu
    exact mixed_bound hL hR hb (rectangle_in_box hL hu)
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA (Edge.nonneg _))
      (Edge.nonneg _)) (Edge.nonneg _)

theorem mass_sum (hL : 0 < L) (hR : 0 < R) (l A : ℝ) (n : ℕ) :
    (∑ c : Cell n, mass l L R A n c) = 4 * (1+L) * (1+R)^2 * A := by
  have he (b : Orthant) : (∑ i : Triple n, mass l L R A n (b,i)) =
      A * (1+L) * (1+R) * (1+R) := by
    simp only [Triple,Fintype.sum_prod_type,mass,← Finset.mul_sum,weight_sum,
      orient_abs _ _ hR.le]
    simp only [← Finset.sum_mul,← Finset.mul_sum,weight_sum,orient_abs _ _ hR.le,abs_of_pos hL]
  rw [Fintype.sum_prod_type]
  simp only [he,Finset.sum_const,Finset.card_univ,show Fintype.card Orthant = 4 by decide,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Curvature.Initial.Rectangular
