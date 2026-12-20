import Curvature.Extension.Radial.Cutoff

/-!
# Derivatives of homogeneous kernels and angular cutoffs

Rescaling by a positive constant is a linear equivalence, so the change of scale
for all derivatives can be computed without regularity at zero. This also applies
to the singular kernels of `sc:ce-radial:profiles`.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A positive dilation is an automorphism of the model space. -/
def dilation (t : ℝ) (ht : 0 < t) : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.equivOfInverse (t • ContinuousLinearMap.id ℝ X)
    (t⁻¹ • ContinuousLinearMap.id ℝ X)
    (fun x => inv_smul_smul₀ ht.ne' x) (fun x => smul_inv_smul₀ ht.ne' x)

theorem iterated_dilation (f : X → V) {t : ℝ} (ht : 0 < t) (x : X) (n : ℕ) :
    iteratedFDeriv ℝ n (fun z => f (t • z)) x = t ^ n • iteratedFDeriv ℝ n f (t • x) := by
  let L := dilation t ht
  have H := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (L x)) n
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at H
  change iteratedFDeriv ℝ n (f ∘ L) x = _
  rw [H]
  ext v
  change iteratedFDeriv ℝ n f (t • x) (fun i => t • v i) = _
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => t) v]
  simp

/-- Homogeneity of degree `m` away from the origin. -/
def Homogeneous (m : ℤ) (f : X → V) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x : X, x ≠ 0 → f (t • x) = t ^ m • f x

theorem Homogeneous.derivative {f : X → V} {m : ℤ}
    (h : Homogeneous m f) (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) (n : ℕ) :
    Homogeneous (m - n) (iteratedFDeriv ℝ n f) := by
  intro t ht x hx
  have he : (fun z => f (t • z)) =ᶠ[𝓝 x] fun z => t ^ m • f z := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    exact h t ht z hz
  have H := (he.iteratedFDeriv ℝ n).eq_of_nhds
  rw [iterated_dilation f ht, iteratedFDeriv_const_smul_apply'
    ((hf x hx).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))] at H
  rw [zpow_sub₀ ht.ne', zpow_natCast, div_eq_inv_mul, ← smul_smul, ← H,
    inv_smul_smul₀ (pow_ne_zero _ ht.ne')]

/-- One operator-norm bound, valid for every ordered list of unit directions. -/
theorem Homogeneous.derivative_bound {f : X → V} {m : ℤ}
    (h : Homogeneous m f) (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : X, x ≠ 0 →
      ‖iteratedFDeriv ℝ n f x‖ ≤ C * ‖x‖ ^ (m - n) := by
  have hc : ContinuousOn (iteratedFDeriv ℝ n f) (sphere 0 1) := by
    intro x hx
    have h₀ : x ≠ 0 := by rintro rfl; simp at hx
    exact ((hf _ h₀).continuousAt_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro x hx
  have hpos := norm_pos_iff.mpr hx
  let z := ‖x‖⁻¹ • x
  have hz : ‖z‖ = 1 := by
    rw [show z = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
      inv_mul_cancel₀ hpos.ne']
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have he := h.derivative hf n ‖x‖ hpos z hz0
  rw [show ‖x‖ • z = x from smul_inv_smul₀ hpos.ne' _] at he
  rw [he, norm_smul, Real.norm_of_nonneg (zpow_nonneg hpos.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC z (by simpa [mem_sphere] using hz)).trans
    (le_max_left _ _)) (zpow_nonneg hpos.le _)

theorem homogeneous_angular (χ : Transition) (d : Dir) : Homogeneous 0 (angular χ d) := by
  intro t ht x _
  rw [angular_scale χ d ht, zpow_zero, one_smul]

theorem theta_eq_angular (χ : Transition) (d : Dir) {x : X} (hx : 1 < ‖x‖) :
    theta χ d =ᶠ[𝓝 x] angular χ d := by
  filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hx] with y hy
  have h : 1 < ‖y‖ := hy
  rw [theta, χ.one (show 1 ≤ 2 * ‖y‖ - 1 by linarith), one_mul]

theorem theta_derivative_bound (χ : Transition) (d : Dir) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : X, ‖iteratedFDeriv ℝ n (theta χ d) x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := (homogeneous_angular χ d).derivative_bound
    (fun _ hx => angular_smooth χ d hx) n
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn
    ((theta_smooth χ d).continuous_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).continuousOn
  refine ⟨max B C, hC.trans (le_max_right _ _), ?_⟩
  intro x
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact (hB x (by simpa [mem_closedBall] using hx)).trans (le_max_left _ _)
  rw [((theta_eq_angular χ d hx).iteratedFDeriv ℝ n).eq_of_nhds]
  have hpos := zero_lt_one.trans hx
  apply (h x (norm_pos_iff.mp hpos)).trans
  rw [zero_sub, zpow_neg, zpow_natCast]
  exact (mul_le_of_le_one_right (zero_le_one.trans hC)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hx.le))).trans (le_max_right _ _)

theorem uniform_theta_derivative_bound (χ : Transition) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dir) (x : X), ‖iteratedFDeriv ℝ n (theta χ d) x‖ ≤ C := by
  choose C hc h using fun d => theta_derivative_bound χ d n
  have h0 (d : Dir) : 0 ≤ C d := zero_le_one.trans (hc d)
  exact ⟨1 + ∑ d, C d, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun d _ => h0 d),
    fun d x => (h d x).trans ((Finset.single_le_sum (f := C)
      (fun a _ => h0 a) (Finset.mem_univ d)).trans (le_add_of_nonneg_left zero_le_one))⟩

end Curvature.Extension.Radial
