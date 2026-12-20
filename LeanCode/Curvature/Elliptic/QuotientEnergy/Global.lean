import Curvature.Elliptic.QuotientEnergy.Shift

/-!
# Global square integrability of the Hessian

This proof of Lemma 7.17 works directly on the whole space. Translate
the original equation and subtract the unshifted one. The scalar term
is estimated by differentiating its pairing with a translated test.
The remaining coefficient increment costs one factor of the step.
The resulting bound on difference quotients gives a global Hessian.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace Curvature.Elliptic.QuotientEnergy

open Sobolev DifferenceQuotient

variable {q : Field Mat} {a b M : ℝ} {k : Index} {u : DotH1 ℝ ℝ} {G U V : Field Point}
    {r : L2Field ℝ} {F : H1 ℝ Point} {f : Field ℝ}

theorem extend_test_bound (hu : MemLp U 2 volume) {C : ℝ}
    (ht : ∀ φ : Test ⊤, (∫ x, ⟪U x,classicalGradient φ x⟫) ≤ C * n₂ (classicalGradient φ))
    (v : DotH1 ℝ ℝ) :
    (∫ x, ⟪U x,v.gradient x⟫) ≤ C * n₂ v.gradient := by
  let A := hu.toLp U
  have he (w : Homogeneous.Space ℝ ℝ) : ⟪A,w.val⟫ ≤ C * ‖w.val‖ := by
    refine (Homogeneous.ι_dense (E := ℝ) ℝ).induction_on w
      (isClosed_le (continuous_const.inner continuous_subtype_val)
        (continuous_const.mul continuous_subtype_val.norm)) ?_
    intro φ
    rw [Homogeneous.ι_val, Homogeneous.testGradient]
    change ⟪A,(Homogeneous.gradient_mem φ).toLp _⟫ ≤ C * ‖(Homogeneous.gradient_mem φ).toLp _‖
    rw [← pair_class hu (Homogeneous.gradient_mem φ), Lp.norm_toLp]
    exact ht φ
  have hi := he (Homogeneous.toCompletion ℝ ℝ v)
  change ⟪A, v.gradient⟫ ≤ C * ‖v.gradient‖ at hi
  rw [L2.inner_def, Lp.norm_def] at hi
  refine le_trans (le_of_eq ?_) hi
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [show A x = U x from hx]

theorem increment_bound (h : Ellipticity q a b M) (hg : MemLp G 2 volume) (k : Index)
    (t : ℝ) (ht : 0 < t) :
    n₂ (shift (t • axis k) (act q G) - act q (shift (t • axis k) G)) ≤ M * t * n₂ G := by
  let y := t • axis k
  have hy := shift_mem hg y
  have hb (x : Point) :
      ‖(shift y (act q G) - act q (shift y G)) x‖ ≤ M * t * ‖shift y G x‖ := by
    have hc := action_increment h k t x (shift y G x)
    rw [abs_of_pos ht, mul_right_comm] at hc
    exact hc
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (.of_forall hb) 2
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy.2.ne) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg h.nonneg ht.le)] at h'
  exact h'.trans_eq (congrArg (M * t * ·) (shift_norm hg y))

theorem shift_test_bound (h : Ellipticity q a b M) (hg : MemLp G 2 volume)
    (hf : MemLp f 2 volume)
    (he : ∀ φ : Test ⊤, (∫ x, ⟪act q G x, classicalGradient φ x⟫) = ∫ x, φ x * f x)
    (k : Index) (t : ℝ) (ht : 0 < t) (φ : Test ⊤) :
    (∫ x, ⟪act q (shift (t • axis k) G - G) x,classicalGradient φ x⟫) ≤
      ((n₂ f + M * n₂ G) * t) * n₂ (classicalGradient φ) := by
  let y := t • axis k
  let V := shift y (act q G) - act q (shift y G)
  have hy := shift_mem hg y
  have hv : MemLp V 2 volume := (shift_mem (mem_action h hg) y).sub (mem_action h hy)
  have hh : act q (shift y G - G) + V = shift y (act q G) - act q G := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, act, V, map_sub]
    abel
  have hφ := Homogeneous.gradient_mem φ
  have hi := pair_add (mem_action h (hy.sub hg)) hv hφ
  rw [hh] at hi
  have ht₁ := translated_equation he y φ
  have ht₂ : (∫ x, ⟪act q G x, classicalGradient φ x⟫) = testShift f φ 0 := by
    simpa [testShift] using he φ
  simp only [Pi.sub_apply, inner_sub_left] at hi
  rw [integral_sub (pair_integrable (shift_mem (mem_action h hg) y) hφ)
    (pair_integrable (mem_action h hg) hφ), ht₁, ht₂] at hi
  have h₁ := (abs_le.mp (test_shift_bound hf k φ t)).2
  rw [abs_of_pos ht] at h₁
  have h₂ := (abs_le.mp ((cauchy hv hφ).trans
    (mul_le_mul_of_nonneg_right (increment_bound h hg k t ht) (n₂_nonneg _)))).1
  change (∫ x, ⟪act q (shift y G - G) x,classicalGradient φ x⟫) ≤ _
  change testShift f φ y - testShift f φ 0 ≤ _ at h₁
  linarith

theorem shift_bound (h : Ellipticity q a b M) (he : Equation q u.gradient r F.value) :
    ShiftBound u.gradient := by
  obtain ⟨f, hf, he'⟩ := scalar_rhs he
  let G := ⇑u.gradient
  have hg : MemLp G 2 volume := Lp.memLp _
  intro k
  let C := (n₂ f + M * n₂ G)
  refine ⟨a⁻¹ * C, fun t ht => ?_⟩
  let D := shift (t • axis k) G - G
  have hd : MemLp D 2 volume := (shift_mem hg _).sub hg
  obtain ⟨v,hv⟩ := shift_energy u (t • axis k)
  have hh := extend_test_bound (mem_action h hd) (shift_test_bound h hg hf he' k t ht) v
  have hi : (∫ x, ⟪act q D x, D x⟫) ≤ C * t * n₂ D := by
    have hn : n₂ v.gradient = n₂ D := congrArg ENNReal.toReal (eLpNorm_congr_ae hv)
    rw [hn] at hh
    refine le_trans (le_of_eq ?_) hh
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  have hn := (coercive h hd).trans hi
  rw [sq, ← mul_assoc] at hn
  change n₂ D ≤ _
  rw [mul_assoc, le_inv_mul_iff₀ h.lower]
  rcases (n₂_nonneg D).eq_or_lt with hD|hD
  · rw [← hD,mul_zero]
    exact mul_nonneg (add_nonneg (n₂_nonneg _) (mul_nonneg h.nonneg (n₂_nonneg _))) ht.le
  exact le_of_mul_le_mul_right hn hD

/-- Lemma 7.17 in the actual homogeneous and inhomogeneous Hilbert spaces. -/
theorem quotient_energy (h : Ellipticity q a b M) (he : Equation q u.gradient r F.value) :
    ∃ H : H1 ℝ Point, Conclusion q a M u r F H :=
  conclusion_of_shift_bound h he (shift_bound h he)

end Curvature.Elliptic.QuotientEnergy
