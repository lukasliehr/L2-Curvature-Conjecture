import Curvature.Initial.SelectedPerturbation.Flat
import Curvature.Initial.SelectedPerturbation.Norm
import Curvature.Initial.SelectedPerturbation.Spatial

/-!
# The six exterior angular norms of a signed spatial differential

The orientation reversal preserves each component's round size.
Use the actual affine exterior strictly outside the cutoff sphere,
and the closed shell estimate at the sphere itself.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.SelectedPerturbation
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open CapArea (Frame frame)
open Inversion (Seed Sign p q)
open Optical.NormalData (plus minus signs)
open Sobolev (axis directional)
open Coercivity (radial jet square size)
open PhysicalVelocity (angular derivative correction)
open FIO.Coercivity (AnnularBound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {w : Sphere} {x : Space} {σ : Sign}
    {j n : ℕ} {a b C K ε : ℝ} {f : Sphere → ℝ}
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

open Bounds (deviation)
open SignedChart (argument)
open ShellRound (length)

theorem signed_size {f : Sign → Sphere → ℝ} (hf : Regular (f plus))
    (hr : f minus = reflect (f plus)) (σ : Sign) (w : Sphere) (hj : j ≤ 2) :
    size (f σ) j w = size (f plus) j (argument σ w) := by
  rcases signs σ with rfl|rfl
  · rw [SignedChart.argument_plus]
  · rw [SignedChart.argument_minus,hr,reflected_size hf _ hj]

theorem size_zero (w : Sphere) (hj : j ≤ 2) : size (fun _ => 0) j w = 0 := by
  have hh (t : Fin j → Fin 2) : test (fun _ => 0) (frame w) t = 0 := by
    rw [test_eq (show Regular (fun _ => 0) from contDiffOn_const) _ _ hj]
    change directional _ (fun _ : Space => (0:ℝ)) w.val = 0
    by_cases h : j = 0
    · subst j
      rfl
    exact Cap.Outer.directional_zero _ _ _ (by simpa using h)
  rw [← norm_slots,show slots (fun _ => 0) j w = 0 from PiLp.ext hh,norm_zero]

structure Shell (u : Seed) (H : ℕ → ℝ) : Prop where
  positive : ∀ i, 0 ≤ H i
  bound : ∀ x : Space, 11/16 ≤ ‖x‖ ∧ ‖x‖ ≤ 3/2 →
    ∀ w i j, j ≤ 2 → length (deviation u) w i j x ≤ H i

def sumCost (H : ℕ → ℝ) := 1 + 2 * √2 + 3 * √3 * H 1 + 9 * H 2

variable {H : ℕ → ℝ} (D : Inversion.Data g h u (3/2)) (s : Shell u H)
include D s

theorem word_bound (hx : 3/4 ≤ ‖x‖) (b : Fin n → Fin 3) (w : Sphere) (hj : j ≤ 2) :
    size (word (deviation u) b x) j w ≤ H n := by
  rcases le_or_gt ‖x‖ (3/2) with ht|ht
  · exact (size_word (D.smooth.sub Inversion.flat_smooth_phase) b x w hj).trans
      (s.bound x ⟨le_trans (by norm_num : (11:ℝ)/16 ≤ 3/4) hx,ht⟩ w n j hj)
  have he : word (deviation u) b x = fun _ => 0 := by
    funext z
    apply CartesianBuffer.locally_zero
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds ht)] with y hy
    exact sub_eq_zero.mpr (D.exterior y (le_of_lt hy) z)
  rw [he,size_zero w hj]
  exact s.positive _

theorem q_bound (hx : 3/4 ≤ ‖x‖) (σ : Sign) (w : Sphere) (hj : j ≤ 2) :
    angular (fun z => q u σ (x,z)) w j ≤
      √3 * H 1 + angular inclusion (argument σ w) j := by
  have hσ : angular (fun z => q u σ (x,z)) w j =
      angular (fun z => q u plus (x,z)) (argument σ w) j := by
    rw [← array_eq,← array_eq]
    refine congrArg norm (PiLp.ext fun i => ?_)
    have hu : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (fun z => q u plus (x,z)) :=
      (Inversion.q_smooth D plus).comp (contMDiff_const.prodMk contMDiff_id)
    exact signed_size (f := fun t z => q u t (x,z) i)
      (regular ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp hu))
      (funext fun z => congrArg (fun y : Space => y i) (q_minus u x z)) σ w hj
  rw [hσ]
  have hc : √(Fintype.card (Fin 3) : ℝ) = √3 := by norm_num
  rw [← hc]
  refine angular_add (s.positive 1) ?_
  intro i
  rw [show (fun z => q u plus (x,z) i) = word (deviation u) ![i] x +
    (fun z : Sphere => z.val i) from funext (q_plus D x i)]
  exact (size_add (word_regular (D.smooth.sub Inversion.flat_smooth_phase) _ _)
    (regular (coordinate i)) _ hj).trans (add_le_add (word_bound D s hx _ _ hj) le_rfl)

theorem dq_bound (hx : 3/4 ≤ ‖x‖) (σ : Sign) (w : Sphere) (hj : j ≤ 2) :
    angular (derivative u σ x) w j ≤ 3 * H 2 := by
  have hc : √(Fintype.card (Fin 3 × Fin 3) : ℝ) = 3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  rw [← hc]
  refine angular_bound (s.positive 2) ?_
  rintro ⟨i,k⟩
  let f := fun t z => derivative u t x z (i,k)
  have he : f plus = word (deviation u) ![i,k] x := funext (derivative_plus D x i k)
  have hh : Regular (f plus) := he.symm ▸ word_regular (D.smooth.sub Inversion.flat_smooth_phase) _ _
  have hr : f minus = reflect (f plus) :=
    funext fun z => congrArg (fun y : EuclideanSpace ℝ (Fin 3 × Fin 3) => y (i,k))
      (derivative_minus u x z)
  exact (signed_size hh hr σ w hj).trans_le (by rw [he]; exact word_bound D s hx _ _ hj)

theorem six (hx : 3/4 ≤ ‖x‖) (σ : Sign) (w : Sphere) :
    (∑ j ∈ Finset.range 3, (angular (fun z => q u σ (x,z)) w j +
      angular (derivative u σ x) w j)) ≤ sumCost H := by
  refine (Finset.sum_le_sum (fun j hj => add_le_add
    (q_bound D s hx σ w (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (dq_bound D s hx σ w (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))).trans_eq ?_
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,
    inclusion_zero,inclusion_one,inclusion_two,sumCost]
  ring

end Curvature.Initial.SelectedPerturbation
