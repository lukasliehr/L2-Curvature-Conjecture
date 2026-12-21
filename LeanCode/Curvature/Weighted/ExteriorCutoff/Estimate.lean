import Curvature.Weighted.ExteriorCutoff.Integral

/-!
# Weighted cutoff on the exterior

`st:fd204-1:exterior-cutoff`. The same positive constant controls both
orders and both cutoffs. The product estimate does not depend on the
target dimension. Finiteness of the weighted class is used only in
the last step.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.ExteriorCutoff

open Sobolev (axis classicalGradient Gradient)
open Elliptic (classicalHessian classicalGradient_smooth)
open FilledMetric (χ χR θR)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {r : ℝ} {x : X}

open Extension.Ball.Density (D₁ D₂ H_apply)

variable {Ω : Region} {s : ℕ} {d : ℝ}

private theorem one_bound (u v C : ℝ≥0∞) :
    u + (v + C * u) ≤ (1 + 3*C) * (u + v) := by
  calc
    _ = u + v + C * u := by ring
    _ ≤ u + v + 3 * C * (u + v) := by
      have hh : C ≤ 3 * C := le_mul_of_one_le_left zero_le (by norm_num)
      exact add_le_add le_rfl (mul_le_mul' hh le_self_add)
    _ = _ := by ring

private theorem two_bound (u v w C : ℝ≥0∞) :
    u + (v + C * u) + (w + 2 * C * v + C * u) ≤ (1 + 3*C) * (u + v + w) := by
  calc
    _ = u + v + w + 2 * C * (u + v) := by ring
    _ ≤ u + v + w + 3 * C * (u + v + w) := by
      exact add_le_add le_rfl (mul_le_mul' (mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≤ 3) C)
        le_self_add)
    _ = _ := by ring

variable [CompleteSpace E]

theorem total_bound {ρ : ℝ} (hr : 1 < r) (hρ : 1 ≤ ρ) (hr' : ρ ≤ r) (hf : ContDiffOn ℝ ∞ f (exterior 1))
    (hs : s = 1 ∨ s = 2)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x, weight x * ‖classicalGradient (χR r) x‖ ≤ C)
    (hh : ∀ x, weight x^2 * ‖classicalHessian (χR r) x‖ ≤ C) :
    total ⊤ s (cut r f) ≤ (1 + 3 * ENNReal.ofReal C) * total (exterior ρ) s f := by
  have hf' : ContDiffOn ℝ ∞ f (exterior ρ) := hf.mono fun _ hy => hρ.trans_lt hy
  have hc : ContDiffOn ℝ ∞ (cut r f) (⊤ : Region) := (cut_smooth hr hf).contDiffOn
  rcases hs with rfl|rfl
  · rw [total_one hc,total_one hf']
    have h := first_size_bound hr hf hρ hr' hC hg 0
    rw [zero_add] at h
    exact (add_le_add (value_size hr hf hr' 0) h).trans (one_bound _ _ _)
  · rw [total_two hc,total_two hf']
    have h := first_size_bound hr hf hρ hr' hC hg (-1)
    rw [neg_add_cancel] at h
    exact (add_le_add (add_le_add (value_size hr hf hr' (-1)) h)
      (second_size_bound hr hf hρ hr' hC hg hh)).trans (two_bound _ _ _ _)

omit [CompleteSpace E] in
theorem exterior_cutoff :
    ∃ C : ℝ, 0 < C ∧
      (∀ r : ℝ, 1 ≤ r → ∀ x : X,
        (x ∉ annulus r → classicalGradient (χR r) x = 0 ∧ classicalHessian (χR r) x = 0 ∧
          classicalGradient (θR r) x = 0 ∧ classicalHessian (θR r) x = 0) ∧
        weight x * ‖classicalGradient (χR r) x‖ = weight x * ‖classicalGradient (θR r) x‖ ∧
        weight x * ‖classicalGradient (χR r) x‖ ≤ C ∧
        weight x^2 * ‖classicalHessian (χR r) x‖ = weight x^2 * ‖classicalHessian (θR r) x‖ ∧
        weight x^2 * ‖classicalHessian (χR r) x‖ ≤ C) ∧
      ∀ (r : ℝ), 1 < r → ∀ (s : ℕ), (s = 1 ∨ s = 2) →
      ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : X → E),
        ContDiffOn ℝ ∞ f (exterior 1) → MemWeighted (exterior 1) s (s - 5/2) f →
        ContDiff ℝ ∞ (cut r f) ∧ (∀ x ∉ exterior 1, cut r f x = 0) ∧
        total ⊤ s (cut r f) ≤ (1 + 3 * ENNReal.ofReal C) * total (exterior 1) s f ∧
        MemWeighted ⊤ s (s - 5/2) (cut r f) := by
  obtain ⟨C,hC,h⟩ := uniform
  refine ⟨C,hC,fun r hr x => ⟨support (zero_lt_one.trans_le hr),h r hr x⟩,?_⟩
  intro r hr s hs E _ _ _ f hf hm
  have ht := total_bound hr le_rfl hr.le hf hs hC.le (fun x => (h r hr.le x).2.1)
    (fun x => (h r hr.le x).2.2.2)
  have hc := cut_smooth hr hf
  refine ⟨hc,fun _ hx => (cut_off hr hf hx).1,ht,?_⟩
  apply (finite_iff (local_all hc.contDiffOn s)).mp
  exact ht.trans_lt (ENNReal.mul_lt_top (by finiteness) ((finite_iff hm.1).mpr hm))

end Curvature.Weighted.ExteriorCutoff
