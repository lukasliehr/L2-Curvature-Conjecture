import Curvature.Harmonic.InteriorFirst.Unit

/-!
# Interior bounds in a harmonic chart

For `st:harmonic-a:interior-first`, the constant is fixed independently
of every manifold and chart. The four scaled norms form one sum.
In particular, the second derivative and the L⁶ first derivative share
one bound when used in the initial coordinates.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic

open Atlas Sobolev Extension.Ball.Density
open RicciCoordinates (Mat)
open Sobolev.Ball (region)
open FixedChart (MetricField measure)

local notation "I" => 𝓘(ℝ, X)

open InteriorFirst (deviation)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {ε r : ℝ}
    {hg : IsRiemannian I g} (h : IsHarmonicChart hg p r ε χ)

namespace InteriorFirst

theorem increment {x y : X} {G : MetricField} {C : ℝ} (hr : 0 < r)
    (hx : x ∈ ball 0 (r/4)) (hy : y ∈ ball 0 (r/4))
    (h : ∀ a ∈ ball 0 (1/4), ∀ b ∈ ball 0 (1/4),
      ‖deviation r G a - deviation r G b‖ ≤ C * √‖a-b‖) :
    ‖G x - G y‖ ≤ C * r ^ (-1/2:ℝ) * √‖x-y‖ := by
  have he := smul_ball hr (1/4)
  rw [← mul_div_assoc,mul_one] at he
  obtain ⟨a,ha,rfl⟩ := he.symm.subset hx
  obtain ⟨b,hb,rfl⟩ := he.symm.subset hy
  have hh := h a ha b hb
  simp only [deviation,Pi.sub_apply,Pi.one_apply,sub_sub_sub_cancel_right] at hh
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,Real.sqrt_mul hr.le,
    show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hr.le,← Real.sqrt_eq_rpow,
    mul_assoc C,inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hr).ne']
  exact hh

include h in
theorem scaled_estimate (hi : ball 0 (9*r/10) ⊆ χ.target) :
    let f := deviation r (metricMatrix χ g)
    ContDiffOn ℝ ∞ f (ball 0 (9/10)) ∧ (∀ y ∈ ball 0 (9/10), ‖f y‖ ≤ 2*ε) ∧
      eLpNorm (D₂ f) 2 (measure 0 (9/10)) ≤ ENNReal.ofReal ε := by
  intro f
  have hr := h.positive
  have hm : MapsTo (fun z : X => r • z) (ball 0 (9/10)) χ.target := by
    apply image_subset_iff.mp
    rw [smul_ball hr,show r*(9/10) = 9*r/10 by ring]
    exact hi
  have hL : ContDiff ℝ ∞ (fun z : X => r • z) := by fun_prop
  have hs : ContDiffOn ℝ ∞ (fun z : X => metricMatrix χ g (r • z)) (ball 0 (9/10)) :=
    (smooth_metricMatrix hg h.atlas).comp hL.contDiffOn hm
  have hf : ContDiffOn ℝ ∞ f (ball 0 (9/10)) := hs.sub (contDiffOn_const (c := (1 : Mat 3)))
  refine ⟨hf,fun y hy => (h.distance_identity (hm hy)).trans h.exp_le.2,?_⟩
  unfold f
  rw [second_two hr,show r*(9/10) = 9*r/10 by ring]
  refine (mul_le_mul_right (h.hessian_bound hi) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_div_cancel₀ _ (Real.sqrt_pos.mpr hr).ne']

end InteriorFirst

include h

theorem IsHarmonicChart.interior_first [T2Space M] (hk : IsCompact (closedBall hg p r)) :
    let G := metricMatrix χ g
    let C := InteriorFirst.constant
    ball 0 (9*r/10) ⊆ χ.target ∧
    (∀ y ∈ χ.target, ‖G y - 1‖ ≤ √3 * (Real.exp ε - 1) ∧ √3 * (Real.exp ε - 1) ≤ 2*ε) ∧
    ENNReal.ofReal (r ^ (-3/2:ℝ)) * eLpNorm (G-1) 2 (measure 0 (r/2)) +
      ENNReal.ofReal (r ^ (-1/2:ℝ)) * eLpNorm (D₁ G) 2 (measure 0 (r/2)) +
      ENNReal.ofReal (√r) * eLpNorm (D₂ G) 2 (measure 0 (r/2)) +
      ENNReal.ofReal (√r) * eLpNorm (D₁ G) 6 (measure 0 (r/4)) ≤ ENNReal.ofReal (C * ε) ∧
    ∀ x ∈ ball 0 (r/4), ∀ y ∈ ball 0 (r/4),
      ‖G x - G y‖ ≤ C * ε * r ^ (-1/2:ℝ) * √‖x-y‖ := by
  intro G C
  have hi := h.nine_tenths hk
  have hr := h.positive
  obtain ⟨hs,hb,hd⟩ := InteriorFirst.scaled_estimate h hi
  obtain ⟨he,hc⟩ := InteriorFirst.unit_estimate h.tolerance.1 hs hb hd
  refine ⟨hi,fun y hy => ⟨h.distance_identity hy,h.exp_le.2⟩,?_,fun _ hx _ hy =>
    InteriorFirst.increment hr hx hy hc⟩
  rw [InteriorFirst.value_two hr,InteriorFirst.first_two hr,InteriorFirst.second_two hr,
    InteriorFirst.first_six hr,show r * (1/2) = r/2 by ring,show r * (1/4) = r/4 by ring] at he
  exact he

theorem IsHarmonicChart.derivative_sum [T2Space M] (hk : IsCompact (closedBall hg p r)) :
    let G := metricMatrix χ g
    eLpNorm (D₁ G) 6 (measure 0 (r/4)) + eLpNorm (D₂ G) 2 (measure 0 (r/2)) ≤
      ENNReal.ofReal (InteriorFirst.constant * ε * r ^ (-1/2:ℝ)) := by
  intro G
  have hh := (h.interior_first hk).2.2.1
  have hr := h.positive
  have hp := Real.sqrt_pos.mpr hr
  rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hr.le,← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv,ENNReal.ofReal_div_of_pos hp,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hp).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm,add_comm,mul_add]
  exact (add_le_add (le_add_left le_rfl) le_rfl).trans hh

end Curvature.Harmonic
