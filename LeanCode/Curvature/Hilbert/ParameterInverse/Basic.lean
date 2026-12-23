import Curvature.Analysis.Leibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Actual parameter derivatives of an operator equation

Theorem `sc:hilbert:parameter-inverse`. The inverse of a path of bounded bijections is the
composition of the path with the smooth inversion map on the open set of invertible operators.
The recursion is the Leibniz rule for the constant identity `A(t) u(t) = f(t)`. The order may be
zero, finite or infinite, and all derivatives are taken within the parameter interval.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Curvature.Hilbert

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {I : Set ℝ} {r : ℕ∞} {A : ℝ → E₀ →L[ℝ] E₁} {S : ℝ → E₁ →L[ℝ] E₀} {f : ℝ → E₁}

/-- `S t` is the two-sided inverse of `A t` for all parameters in `I`. -/
structure InversePath (I : Set ℝ) (A : ℝ → E₀ →L[ℝ] E₁) (S : ℝ → E₁ →L[ℝ] E₀) : Prop where
  left : ∀ t ∈ I, (S t).comp (A t) = .id ℝ E₀
  right : ∀ t ∈ I, (A t).comp (S t) = .id ℝ E₁

namespace InversePath

omit [CompleteSpace E₀] in
theorem solve (h : InversePath I A S) {t : ℝ} (ht : t ∈ I) (y : E₁) : A t (S t y) = y :=
  DFunLike.congr_fun (h.right t ht) y

omit [CompleteSpace E₀] in
theorem recover (h : InversePath I A S) {t : ℝ} (ht : t ∈ I) (x : E₀) : S t (A t x) = x :=
  DFunLike.congr_fun (h.left t ht) x

/-- The bounded inverse makes `A t` a topological equivalence. -/
def equiv (h : InversePath I A S) {t : ℝ} (ht : t ∈ I) : E₀ ≃L[ℝ] E₁ :=
  ContinuousLinearEquiv.equivOfInverse (A t) (S t) (h.recover ht) (h.solve ht)

/-- A bijective bounded map between Banach spaces has a bounded inverse, so the hypothesis of the
theorem is the bijectivity of each operator. -/
theorem of_bijective [CompleteSpace E₁] (hA : ∀ t ∈ I, Function.Bijective (A t)) :
    ∃ S : ℝ → E₁ →L[ℝ] E₀, InversePath I A S := by
  classical
  let e (t : ℝ) (ht : t ∈ I) : E₀ ≃L[ℝ] E₁ :=
    ContinuousLinearEquiv.ofBijective (A t) (LinearMap.ker_eq_bot.mpr (hA t ht).1)
      (LinearMap.range_eq_top.mpr (hA t ht).2)
  refine ⟨fun t => if ht : t ∈ I then (e t ht).symm.toContinuousLinearMap else 0, ?_, ?_⟩
  · intro t ht
    rw [dif_pos ht]
    ext x
    exact (e t ht).symm_apply_apply x
  · intro t ht
    rw [dif_pos ht]
    ext y
    exact (e t ht).apply_symm_apply y

theorem contDiffOn (h : InversePath I A S) (hA : ContDiffOn ℝ r A I) : ContDiffOn ℝ r S I := by
  intro t ht
  have he : A t = (h.equiv ht : E₀ →L[ℝ] E₁) := rfl
  have hi : ContDiffAt ℝ r ContinuousLinearMap.inverse (A t) := by
    rw [he]
    exact contDiffAt_map_inverse (h.equiv ht)
  refine (hi.comp_contDiffWithinAt t (hA t ht)).congr (fun s hs => ?_) ?_
  · exact (ContinuousLinearMap.inverse_equiv (h.equiv hs)).symm
  · exact (ContinuousLinearMap.inverse_equiv (h.equiv ht)).symm

end InversePath

omit [CompleteSpace E₀] in
/-- Differentiating `A u = f` and isolating the undifferentiated operator. -/
theorem parameter_recursion {u : ℝ → E₀} (hs : UniqueDiffOn ℝ I) (hA : ContDiffOn ℝ r A I)
    (hu : ContDiffOn ℝ r u I) (he : ∀ t ∈ I, A t (u t) = f t) {m : ℕ} (hm : (m : ℕ∞) ≤ r)
    {t : ℝ} (ht : t ∈ I) :
    A t (iteratedDerivWithin m u I t) = iteratedDerivWithin m f I t -
      ∑ j ∈ Finset.Icc 1 m, m.choose j •
        iteratedDerivWithin j A I t (iteratedDerivWithin (m - j) u I t) := by
  have hl := Time.iterated_bilinear hs (ContinuousLinearMap.id ℝ (E₀ →L[ℝ] E₁)) hA hu m hm t ht
  have hf : iteratedDerivWithin m (fun s => ContinuousLinearMap.id ℝ (E₀ →L[ℝ] E₁) (A s) (u s))
      I t = iteratedDerivWithin m f I t :=
    iteratedDerivWithin_congr (fun s hs' => he s hs') ht
  rw [hf, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)] at hl
  have hi : Finset.Ico (0 + 1) (m + 1) = Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hi] at hl
  simp only [Nat.choose_zero_right, one_smul, iteratedDerivWithin_zero, Nat.sub_zero,
    ContinuousLinearMap.id_apply] at hl
  exact eq_sub_of_add_eq hl.symm

/-- **Theorem `sc:hilbert:parameter-inverse`.** The inverse path and the solution have the
regularity of the data, the derivatives of the solution satisfy the recursion, and they are
bounded by it wherever the inverses are bounded. -/
theorem parameter_inverse (hI : I.OrdConnected) (hne : I.Nontrivial) (hA : ContDiffOn ℝ r A I)
    (hf : ContDiffOn ℝ r f I) (hS : InversePath I A S) :
    ContDiffOn ℝ r S I ∧ ContDiffOn ℝ r (fun t => S t (f t)) I ∧
      (∀ m : ℕ, 1 ≤ m → (m : ℕ∞) ≤ r → ∀ t ∈ I,
        A t (iteratedDerivWithin m (fun t => S t (f t)) I t) = iteratedDerivWithin m f I t -
          ∑ j ∈ Finset.Icc 1 m, m.choose j • iteratedDerivWithin j A I t
            (iteratedDerivWithin (m - j) (fun t => S t (f t)) I t)) ∧
      ∀ I' ⊆ I, ∀ K : ℝ, 0 ≤ K → (∀ t ∈ I', ‖S t‖ ≤ K) → ∀ m : ℕ, 1 ≤ m → (m : ℕ∞) ≤ r →
        ∀ t ∈ I', ‖iteratedDerivWithin m (fun t => S t (f t)) I t‖ ≤
          K * (‖iteratedDerivWithin m f I t‖ + ∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) *
            ‖iteratedDerivWithin j A I t‖ *
              ‖iteratedDerivWithin (m - j) (fun t => S t (f t)) I t‖) := by
  have hs := Time.uniqueDiff hI hne
  have hi := hS.contDiffOn hA
  have hu : ContDiffOn ℝ r (fun t => S t (f t)) I := hi.clm_apply hf
  have hr {m : ℕ} (hm : (m : ℕ∞) ≤ r) {t : ℝ} (ht : t ∈ I) :=
    parameter_recursion hs hA hu (fun t ht => hS.solve ht (f t)) hm ht
  refine ⟨hi, hu, fun m _ hm t ht => hr hm ht, fun I' hI' K hK hb m _ hm t ht => ?_⟩
  have h₁ := hS.recover (hI' ht) (iteratedDerivWithin m (fun t => S t (f t)) I t)
  rw [hr hm (hI' ht)] at h₁
  rw [← h₁]
  refine ((S t).le_opNorm _).trans (mul_le_mul (hb t ht) ?_ (norm_nonneg _) hK)
  refine (norm_sub_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)) _)
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Nat.cast_nonneg _)

/-- A solution of the operator equation has the regularity of the operators and the data. -/
theorem solution_path [CompleteSpace E₁] {u : ℝ → E₀} (hA : ContDiffOn ℝ r A I)
    (hb : ∀ t ∈ I, Function.Bijective (A t)) (hf : ContDiffOn ℝ r f I)
    (hu : ∀ t ∈ I, A t (u t) = f t) : ContDiffOn ℝ r u I := by
  obtain ⟨S, hS⟩ := InversePath.of_bijective hb
  refine ((hS.contDiffOn hA).clm_apply hf).congr fun t ht => ?_
  rw [← hu t ht, hS.recover ht]

end Curvature.Hilbert
