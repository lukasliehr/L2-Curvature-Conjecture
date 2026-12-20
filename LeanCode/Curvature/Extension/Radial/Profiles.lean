import Curvature.Extension.Radial.VectorProfile

/-!
# Smoothness and support of the two kernels
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Distributions

noncomputable section

namespace Curvature.Extension.Radial

theorem K₂_entries (d : Dir) (i j : Spatial) :
    Homogeneous (-1) (fun x => K₂ d x 1 i j) ∧ K₂ d 0 1 i j = 0 ∧
    (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ (fun x => K₂ d x 1 i j) x) ∧
    (∀ x, x ∉ cone d → K₂ d x 1 i j = 0) := by
  have H := scalarProfile_compact d
  simp only [K₂_apply, one_smul]
  exact ⟨ray_homogeneous (-2) (fun z => scalarProfile d z i j),
    ray_zero (H.support i j) (-2), ray_smooth (H.support i j) (H.smooth i j) (-2),
    fun _ hx => ray_support (H.support i j) (-2) hx⟩

theorem K₁_entries (d : Dir) (k i j : Spatial) :
    Homogeneous (-2) (fun x => kernelColumn d k x i j) ∧ kernelColumn d k 0 i j = 0 ∧
    (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ (fun x => kernelColumn d k x i j) x) ∧
    (∀ x, x ∉ cone d → kernelColumn d k x i j = 0) := by
  have H := vectorProfile_compact d k
  exact ⟨ray_homogeneous (-3) (fun z => vectorProfile d k z i j),
    ray_zero (H.support i j) (-3), ray_smooth (H.support i j) (H.smooth i j) (-3),
    fun _ hx => ray_support (H.support i j) (-3) hx⟩

theorem profile_derivative_bounds (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Dir, ∀ i j : Spatial, ∀ x : X, x ≠ 0 →
      ‖iteratedFDeriv ℝ l (fun x => K₂ d x 1 i j) x‖ ≤ C * ‖x‖ ^ ((-1 : ℤ) - l) ∧
      ∀ k : Spatial, ‖iteratedFDeriv ℝ l (fun x => kernelColumn d k x i j) x‖ ≤
        C * ‖x‖ ^ ((-2 : ℤ) - l) := by
  let A := Dir × Spatial × Spatial
  let B := Dir × Spatial × Spatial × Spatial
  choose c hc h using fun a : A => (K₂_entries a.1 a.2.1 a.2.2).1.derivative_bound
    (K₂_entries a.1 a.2.1 a.2.2).2.2.1 l
  choose d hd g using fun b : B => (K₁_entries b.1 b.2.1 b.2.2.1 b.2.2.2).1.derivative_bound
    (K₁_entries b.1 b.2.1 b.2.2.1 b.2.2.2).2.2.1 l
  have h₀ (a) : 0 ≤ c a := zero_le_one.trans (hc a)
  have h₁ (b) : 0 ≤ d b := zero_le_one.trans (hd b)
  have hc' : 0 ≤ ∑ a, c a := Finset.sum_nonneg fun a _ => h₀ a
  have hd' : 0 ≤ ∑ b, d b := Finset.sum_nonneg fun b _ => h₁ b
  refine ⟨1 + (∑ a, c a) + ∑ b, d b, by positivity, ?_⟩
  intro a i j x hx
  constructor
  · apply (h (a,i,j) x hx).trans
    apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (norm_nonneg _) _)
    exact (Finset.single_le_sum (f := c) (fun t _ => h₀ t) (Finset.mem_univ _)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hd'))
  · intro k
    apply (g (a,k,i,j) x hx).trans
    apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (norm_nonneg _) _)
    exact (Finset.single_le_sum (f := d) (fun t _ => h₁ t) (Finset.mem_univ _)).trans
      (le_add_of_nonneg_left (add_nonneg zero_le_one hc'))

end Curvature.Extension.Radial
