import Curvature.FIO.Branch.Sharp

/-!
# Frequency derivatives of a cutoff homogeneous field

Lemma 26.3 (`st:fio-b:regularization`). These estimates apply to
the deviation itself and to every spatial derivative, viewed as
a field of continuous multilinear maps.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_two (f : X → E) (ξ : X) :
    ‖iteratedFDeriv ℝ 2 f ξ‖ = ‖fderiv ℝ (fderiv ℝ f) ξ‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]

theorem product_second {f : X → E} {u : X → ℝ} {ξ : X}
    (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set X)) (hu : ContDiff ℝ ∞ u) (hξ : ξ ≠ 0) :
    ‖fderiv ℝ (fderiv ℝ (fun y => u y • f y)) ξ‖ ≤
      ‖u ξ‖ * ‖fderiv ℝ (fderiv ℝ f) ξ‖ + 2 * ‖fderiv ℝ u ξ‖ * ‖fderiv ℝ f ξ‖ +
      ‖fderiv ℝ (fderiv ℝ u) ξ‖ * ‖f ξ‖ := by
  have ho : IsOpen ({0}ᶜ : Set X) := isClosed_singleton.isOpen_compl
  have hx : ξ ∈ ({0}ᶜ : Set X) := hξ
  have hh := norm_iteratedFDerivWithin_smul_le hu.contDiffOn hf ho.uniqueDiffOn hx
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx] at hh
  norm_num [Finset.sum_range_succ, Nat.choose,norm_two] at hh
  rw [show (2:ℕ) - 0 = 2 from rfl,show (2:ℕ) - 1 = 1 from rfl,show (2:ℕ) - 2 = 0 from rfl,
    norm_two,norm_iteratedFDeriv_one,norm_iteratedFDeriv_zero] at hh
  exact hh

structure FrequencyBounds (C : ℝ) (f : X → E) : Prop where
  smooth : ContDiffOn ℝ ∞ f ({0}ᶜ : Set X)
  size : ∀ ξ : X, ‖f ξ‖ ≤ C * ‖ξ‖
  first : ∀ ξ : X, ξ ≠ 0 → ‖fderiv ℝ f ξ‖ ≤ C
  second : ∀ ξ : X, ξ ≠ 0 → ‖ξ‖ * ‖fderiv ℝ (fderiv ℝ f) ξ‖ ≤ C

theorem FrequencyBounds.mono {C A : ℝ} {f : X → E} (h : FrequencyBounds C f) (hle : C ≤ A) : FrequencyBounds A f :=
  ⟨h.smooth,fun ξ => (h.size ξ).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
    fun ξ hξ => (h.first ξ hξ).trans hle,fun ξ hξ => (h.second ξ hξ).trans hle⟩

theorem FrequencyBounds.difference {C : ℝ} {f : X → E} (h : FrequencyBounds C f) (ξ ζ : X) :
    ‖f ξ - f ζ‖ ≤ C * ‖ξ-ζ‖ :=
  punctured_difference h.size (fun _ hξ => (h.smooth.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hξ)).differentiableAt (by simp)) h.first ξ ζ

private theorem scale_second {r a b c e f g h C m n : ℝ} (hr : 0 ≤ r) (ha : a ≤ 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : 0 ≤ f)
    (hC : 0 ≤ C) (h1 : r * b ≤ C) (h2 : r * c ≤ m) (h3 : e ≤ C)
    (h4 : r^2 * f ≤ n) (h5 : g ≤ C * r) (h6 : h ≤ a*b + 2*c*e + f*g) :
    r * h ≤ C + 2 * m * C + n * C := by
  calc
    _ ≤ r * (a*b + 2*c*e + f*g) := mul_le_mul_of_nonneg_left h6 hr
    _ ≤ r * (1*b + 2*c*C + f*(C*r)) := by gcongr
    _ = r*b + 2*(r*c)*C + (r^2*f)*C := by ring
    _ ≤ _ := by gcongr

theorem Data.cutoff_bounds (d : Data) {f : X → X → E} (h : Homogeneous d.K f) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (N : Scale) (x : X), FrequencyBounds B (fun ξ => d.τ N ξ • f x ξ) := by
  obtain ⟨C,hC,hb⟩ := h.bounds d.compact
  have hp := d.mρ_nonneg
  have hq := d.m₂_nonneg
  have hcp : 0 ≤ C := zero_le_one.trans hC
  let B := C + 2 * d.mρ * C + d.m₂ * C
  have hB : C ≤ B := le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))
  refine ⟨B,hC.trans hB,fun N x => ⟨(d.smooth_τ N).contDiffOn.smul (h.smooth_ξ x),
    ?_,?_,?_⟩⟩
  · intro ξ
    by_cases hξ : ξ = 0
    · simp [hξ,h.zero]
    have ht := d.τ_mem N ξ
    rw [norm_smul_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
      ((hb x ξ hξ).1.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
  · intro ξ hξ
    obtain ⟨ha,hb',_⟩ := hb x ξ hξ
    have hh := product_first (h.differentiable x hξ)
      ((d.smooth_τ N).differentiable (by simp) ξ) (d.τ_mem N ξ)
    refine hh.trans ((add_le_add hb' (mul_le_mul_of_nonneg_left ha (norm_nonneg _))).trans ?_)
    have ht := mul_le_mul_of_nonneg_right (d.τ_derivative_bound N ξ) hcp
    unfold B
    linarith only [ht,mul_nonneg hp hcp,mul_nonneg hq hcp]
  · intro ξ hξ
    obtain ⟨ha,hb',hc⟩ := hb x ξ hξ
    have ht := d.τ_mem N ξ
    have hu : ‖d.τ N ξ‖ ≤ 1 := by rw [Real.norm_of_nonneg ht.1]; exact ht.2
    exact scale_second (norm_nonneg ξ) hu (by positivity) (by positivity)
      (by positivity) hcp hc (d.τ_derivative_bound N ξ) hb' (d.τ_second_bound N ξ) ha
      (product_second (h.smooth_ξ x) (d.smooth_τ N) hξ)

end Curvature.FIO.Branch
