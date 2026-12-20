import Curvature.Harmonic.Localization
import Curvature.Harmonic.DifferenceBounds
import Curvature.Harmonic.DifferenceProducts.Leibniz

/-!
# Moving finite differences past a smooth cutoff

Step 4 of Lemma 17.32 (`sc:harmonic:ricci-flat-smooth`). The bound for
a difference of a cutoff uses only a directional derivative of the same
order. We commute differences with the scalar factors in every summand
of the localized Hessian, retaining both mixed terms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace Curvature.RicciCoordinates.Difference

variable {η f : Scalar} {e a b : Fin 3} {m : ℕ}

theorem smooth_delta (hη : ContDiff ℝ ∞ η) (e : Fin 3) (h : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (delta e h j η) := by
  induction j with
  | zero => exact hη
  | succ j ih =>
    rw [delta_succ]
    exact contDiff_const.mul ((ih.comp (contDiff_id.add contDiff_const)).sub ih)

private theorem part_diff (hη : ContDiff ℝ ∞ η) (a e : Fin 3) (h : ℝ) :
    part a (diff e h η) = diff e h (part a η) := by
  have hd := hη.differentiable (by simp)
  have ht : Differentiable ℝ (fun x => η (x + h • axis e)) :=
    hd.comp (differentiable_id.add_const _)
  funext x
  change fderiv ℝ (fun y => h⁻¹ • (η (y + h • axis e) - η y)) x (axis a) = _
  rw [fderiv_fun_const_smul (f := fun y => η (y + h • axis e) - η y) ((ht x).sub (hd x)),
    fderiv_fun_sub (ht x) (hd x), fderiv_comp_add_right]
  rfl

/-- All classical derivative slots commute with the finite difference. -/
theorem part_delta (hη : ContDiff ℝ ∞ η) (a e : Fin 3) (h : ℝ) (j : ℕ) :
    part a (delta e h j η) = delta e h j (part a η) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [delta_succ, delta_succ, part_diff (smooth_delta hη e h j), ih]

private theorem diff_bound (hη : ContDiff ℝ ∞ η) {C : ℝ}
    (hc : ∀ x, ‖part e η x‖ ≤ C) {h : ℝ} (hh : 0 < h) (x : X 3) :
    ‖diff e h η x‖ ≤ C := by
  let p := fun s : ℝ => η (x + s • axis e)
  have hd (s : ℝ) : HasDerivAt p (part e η (x + s • axis e)) s := by
    have hu := ((hasDerivAt_id' s).smul_const (axis e)).const_add x
    rw [one_smul] at hu
    exact (hη.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hu
  have he := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) (fun s _ => (hd s).deriv.symm ▸ hc (x + s • axis e))
    (mem_univ 0) (mem_univ h)
  simp only [p, zero_smul, add_zero, sub_zero, Real.norm_of_nonneg hh.le] at he
  rw [diff, norm_mul, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_le_iff₀ hh, mul_comm h]
  exact he

/-- A bound for the repeated directional derivative is already a bound
for the normalized difference at every positive step. -/
theorem delta_bound (hη : ContDiff ℝ ∞ η) {C : ℝ}
    (hc : ∀ x, ‖(part e)^[m] η x‖ ≤ C) {h : ℝ} (hh : 0 < h) (x : X 3) :
    ‖delta e h m η x‖ ≤ C := by
  induction m generalizing η x with
  | zero => exact hc x
  | succ j ih =>
    rw [delta_succ]
    apply diff_bound (smooth_delta hη e h j) _ hh
    rw [part_delta hη]
    exact ih (part_smooth hη e) hc

/-- The order and cutoff are fixed before the step tends to zero. -/
theorem uniform_delta_cutoff (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (e : Fin 3) (m : ℕ) : Uniform volume ⊤ (fun h => delta e h m η) := by
  have hp : ContDiff ℝ ∞ ((part e)^[m] η) ∧ HasCompactSupport ((part e)^[m] η) := by
    induction m with
    | zero => exact ⟨hη, hk⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨part_smooth ih.1 e, part_compact ih.2 e⟩
  obtain ⟨C,hC⟩ := hp.2.exists_bound_of_continuous hp.1.continuous
  have hC₀ := (norm_nonneg _).trans (hC 0)
  refine ⟨C,hC₀,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hb : ∀ᵐ x ∂volume, ‖delta e h m η x‖ ≤ C :=
    .of_forall (delta_bound hη hC hh)
  refine ⟨memLp_top_of_bound (smooth_delta hη e h m).continuous.aestronglyMeasurable C hb, ?_⟩
  rw [mul_one, eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal hC₀ (eLpNormEssSup_le_of_ae_bound hb)

/-- Every term left over after removing the leading product has at least
one difference on the smooth factor. This includes the empty sum at zero. -/
theorem uniform_cutoff_commutator (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hf : ∀ j, j < m → Uniform volume 2 (fun h => delta e h j f)) :
    Uniform volume 2 (fun h x => delta e h m (fun y => η y * f y) x -
      η x * delta e h m f x) := by
  simp_rw [delta_mul_sub]
  refine Controlled.sum (fun j => ?_) (by norm_num)
  have hl : m - (j.val+1) < m := by omega
  have ht := (hf _ hl).translate (fun h => (j.val+1) • (h • axis e))
  exact (ht.mul_left (uniform_delta_cutoff hη hk e (j.val+1))).const_mul _

/-- Move the top difference past localization in any ordered Hessian
slot. The leading products are exactly the given localized second
derivative. Only lower order differences enter the error estimates. -/
theorem uniform_delta_cutoffSecond {F : Fin 3 → Scalar} {H : Fin 3 → Fin 3 → Scalar}
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hf : ∀ j, j < m → Uniform volume 2 (fun h => delta e h j f))
    (hF : ∀ u j, j < m → Uniform volume 2 (fun h => delta e h j (F u)))
    (hH : ∀ u v j, j < m → Uniform volume 2 (fun h => delta e h j (H u v)))
    (hw : Uniform volume 2 (fun h => cutoffSecond η (delta e h m f)
      (fun u => delta e h m (F u)) (fun u v => delta e h m (H u v)) a b)) :
    Uniform volume 2 (fun h => delta e h m (cutoffSecond η f F H a b)) := by
  have h₀ := uniform_cutoff_commutator hη hk (hH a b)
  have h₁ := uniform_cutoff_commutator (part_smooth hη a) (part_compact hk a) (hF b)
  have h₂ := uniform_cutoff_commutator (part_smooth hη b) (part_compact hk b) (hF a)
  have h₃ := uniform_cutoff_commutator (part_smooth (part_smooth hη b) a)
    (part_compact (part_compact hk b) a) hf
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  apply (hw.add ((h₀.add h₁ hp).add (h₂.add h₃ hp) hp) hp).congr
  exact .of_forall fun h => .of_forall fun x => by
    unfold cutoffSecond
    simp only [delta_add]
    ring

end Curvature.RicciCoordinates.Difference
