import Curvature.Harmonic.Difference

/-!
# Ordered finite differences on translated products

Steps 2 and 4 of `sc:harmonic:ricci-flat-smooth`. Each difference falling
on the first factor translates the second factor by exactly one step.
The local a.e. statement uses a separate conull set for each step size.
-/

open Filter MeasureTheory Metric Finset
open scoped ENNReal Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference

theorem delta_add (e : Fin 3) (h : ℝ) (n : ℕ) (f g : Scalar) (x : X 3) :
    delta e h n (fun y => f y + g y) x = delta e h n f x + delta e h n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [delta_succ, diff, ih]; ring

theorem delta_sub (e : Fin 3) (h : ℝ) (n : ℕ) (f g : Scalar) (x : X 3) :
    delta e h n (fun y => f y - g y) x = delta e h n f x - delta e h n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [delta_succ, diff, ih]; ring

theorem delta_const_mul (e : Fin 3) (h : ℝ) (n : ℕ) (c : ℝ) (f : Scalar) (x : X 3) :
    delta e h n (fun y => c * f y) x = c * delta e h n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [delta_succ, diff, ih]; ring

theorem delta_const_succ (e : Fin 3) (h : ℝ) (n : ℕ) (c : ℝ) (x : X 3) :
    delta e h (n+1) (fun _ => c) x = 0 := by
  induction n generalizing x with
  | zero => simp [delta_succ, diff]
  | succ n ih => rw [delta_succ]; simp only [diff, ih, sub_self, mul_zero]

theorem delta_sum (e : Fin 3) (h : ℝ) (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Scalar)
    (x : X 3) :
    delta e h n (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, delta e h n (f i) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [delta_succ, diff, ih, ← sum_sub_distrib, Finset.mul_sum]

theorem diff_mul (e : Fin 3) (h : ℝ) (f g : Scalar) (x : X 3) :
    diff e h (fun y => f y * g y) x =
      f x * diff e h g x + diff e h f x * g (x + h • axis e) := by
  unfold diff
  ring

/-- The order of the inverse factors is fixed by the forward product rule. -/
theorem diff_inverse {g : X 3 → Mat 3} {e : Fin 3} {h : ℝ} {x : X 3}
    (hx : (g x).det ≠ 0) (hy : (g (x + h • axis e)).det ≠ 0) (i j : Fin 3) :
    diff e h (fun y => (g y)⁻¹ i j) x =
      -(∑ a, ∑ b, (g x)⁻¹ i a * diff e h (fun y => g y a b) x * (g (x + h • axis e))⁻¹ b j) := by
  let y := x + h • axis e
  have ha := (g x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hx)
  have hb := (g y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hy)
  have he := congrArg (fun A : Mat 3 => A i j) (Matrix.inv_sub_inv (iff_of_true ha hb))
  simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul] at he
  unfold diff
  rw [← neg_sub, mul_neg, he, Finset.sum_comm]
  congr 1
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by unfold y; ring

private theorem pascal (n : ℕ) (u : ℕ → ℝ) :
    (∑ j ∈ range (n+1), (n.choose j : ℝ) * (u (j+1) + u j)) =
      ∑ j ∈ range (n+1+1), ((n+1).choose j : ℝ) * u j := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_range_succ' (fun j => ((n+1).choose j : ℝ) * u j) (n+1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [add_assoc, sum_range_succ (fun j => (n.choose (j+1) : ℝ) * u (j+1)) n,
    sum_range_succ' (fun j => (n.choose j : ℝ) * u j) n]
  simp

/-- All the translates in the product formula have shift plus order at most `n`. -/
theorem delta_mul (e : Fin 3) (h : ℝ) (n : ℕ) (f g : Scalar) (x : X 3) :
    delta e h n (fun y => f y * g y) x =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) *
        (delta e h j f x * delta e h (n-j) g (x + j • (h • axis e))) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let u (j : ℕ) := delta e h j f x * delta e h (n+1-j) g (x + j • (h • axis e))
    rw [delta_succ, diff, ih, ih, ← sum_sub_distrib, Finset.mul_sum, ← pascal n u]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    unfold u
    rw [Nat.add_sub_add_right, show n+1-j = n-j+1 by omega, delta_succ, delta_succ,
      add_smul, one_smul, add_right_comm x (h • axis e), ← add_assoc x]
    unfold diff
    ring

/-- Isolate the principal term. Every remaining term differentiates `f`
at least once and uses strictly fewer than `n` differences of `g`. -/
theorem delta_mul_sub (e : Fin 3) (h : ℝ) (n : ℕ) (f g : Scalar) (x : X 3) :
    delta e h n (fun y => f y * g y) x - f x * delta e h n g x =
      ∑ j : Fin n, (n.choose (j.val+1) : ℝ) *
        (delta e h (j.val+1) f x *
          delta e h (n-(j.val+1)) g (x + (j.val+1) • (h • axis e))) := by
  rw [delta_mul, sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, delta_zero, Nat.sub_zero, zero_smul,
    add_zero, one_mul, add_sub_cancel_right]
  exact (Fin.sum_univ_eq_sum_range (fun j => (n.choose (j+1) : ℝ) *
    (delta e h (j+1) f x * delta e h (n-(j+1)) g (x + (j+1) • (h • axis e)))) n).symm

variable {V : Region₃} {S : Set (X 3)} {f g : Scalar}

theorem eventually_shift_mem (hs : IsCompact S) (ho : S ⊆ V) (e : Fin 3) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ S, x + k • (h • axis e) ∈ V := by
  obtain ⟨r, hr, hsub⟩ := hs.exists_cthickening_subset_open V.isOpen ho
  have ht : Tendsto (fun h : ℝ => k • (h • axis e)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => k • (h • axis e)) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) (hc.tendsto 0)
  filter_upwards [ht.eventually (closedBall_mem_nhds _ hr)] with h hh x hx
  apply hsub
  apply mem_cthickening_of_dist_le _ x r S hx
  simpa [mem_closedBall, dist_eq_norm] using hh

theorem eventually_delta_eq (hs : IsCompact S) (ho : S ⊆ V)
    (he : f =ᵐ[volume.restrict V] g) (e : Fin 3) (j k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      (fun x => delta e h j f (x + k • (h • axis e))) =ᵐ[volume.restrict S]
        fun x => delta e h j g (x + k • (h • axis e)) := by
  induction j generalizing k with
  | zero =>
    filter_upwards [eventually_shift_mem hs ho e k] with h hh
    have he' := (ae_restrict_iff' V.isOpen.measurableSet).mp he
    have ht := (measurePreserving_add_right volume (k • (h • axis e))).quasiMeasurePreserving.ae he'
    exact (ae_restrict_iff' hs.measurableSet).mpr (ht.mono fun x hx hx' => hx (hh x hx'))
  | succ j ih =>
    filter_upwards [ih k, ih (k+1)] with h hk hk'
    filter_upwards [hk, hk'] with x hx hx'
    simp only [add_smul, one_smul, ← add_assoc] at hx'
    simp only [delta_succ, diff, hx, hx']

end Curvature.RicciCoordinates.Difference
