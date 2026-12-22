import Curvature.Exterior.ScaledPhase.Symbols
import Curvature.Optical.JetProducts

/-!
# Mixed derivatives of the Hamiltonian

For `st:fd094-2:higher-momentum` the position derivative of the
velocity is the negative transpose of the momentum derivative of
the force. Only the latter needs a small first-jet hypothesis.
-/

open Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.Momentum

open Angular (Space)
open ScaledPhase (Pair)
open Optical.JetProducts (jet term)

variable {Λ R R₀ S t L ε : ℝ} {d : ScaledPhase Λ R R₀ S} {z : Pair}

/-- Pair the two gradients against independent constant directions. -/
theorem first_partials (ht : t ∈ d.J) (hz : z.snd ≠ 0) (a b : Space) :
    ⟪d.force t z, a⟫ = fderiv ℝ (d.symbol t) z (WithLp.toLp 2 (a,0)) ∧
    ⟪-d.velocity t z, b⟫ = fderiv ℝ (d.symbol t) z (WithLp.toLp 2 (0,b)) := by
  let A := (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm.toContinuousLinearMap
  have h : HasFDerivAt (d.symbol t) (fderiv ℝ (d.symbol t) z) (A (z.fst,z.snd)) :=
    ((d.symbols_smooth ht hz).1.differentiableAt (by simp)).hasFDerivAt
  have h₁ := A.hasFDerivAt.comp z.fst (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.fst z.snd)
  have h₂ := A.hasFDerivAt.comp z.snd (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.fst z.snd)
  have f₁ := (h.comp z.fst (f := fun y => A (y,z.snd)) h₁).fderiv
  have f₂ := (h.comp z.snd (f := fun y => A (z.fst,y)) h₂).fderiv
  rw [ScaledPhase.force, ScaledPhase.W, ScaledPhase.velocity, ScaledPhase.V, neg_neg,
    inner_gradient_left, inner_gradient_left]
  exact ⟨DFunLike.congr_fun f₁ a, DFunLike.congr_fun f₂ b⟩

private theorem differentiate {f : Pair → Space} {H : Pair → ℝ} {v : Pair} {a : Space}
    (hf : ContDiffAt ℝ ∞ f z) (hh : ContDiffAt ℝ ∞ H z)
    (he : (fun y => ⟪f y,a⟫) =ᶠ[𝓝 z] fun y => fderiv ℝ H y v) (u : Pair) :
    ⟪fderiv ℝ f z u, a⟫ = fderiv ℝ (fderiv ℝ H) z u v := by
  have hd := (hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) u
  rw [fderiv_inner_apply ℝ (hf.differentiableAt (by simp)) (differentiableAt_const a),
    fderiv_clm_apply hd (differentiableAt_const v)] at h
  simpa using h

theorem cross (ht : t ∈ d.J) (hz : z.snd ≠ 0) (a b : Space) :
    ⟪fderiv ℝ (d.velocity t) z (WithLp.toLp 2 (a,0)), b⟫ =
      -⟪fderiv ℝ (d.force t) z (WithLp.toLp 2 (0,b)), a⟫ := by
  obtain ⟨hh,hv,hw⟩ := d.symbols_smooth ht hz
  have hn : ∀ᶠ y : Pair in 𝓝 z, y.snd ≠ 0 :=
    (WithLp.sndL 2 ℝ Space Space).continuous.continuousAt.eventually_ne hz
  let A : Pair := WithLp.toLp 2 (a,0)
  let B : Pair := WithLp.toLp 2 (0,b)
  have h₁ := differentiate (f := -(d.velocity t)) (v := B) (a := b) hv.neg hh
    (hn.mono fun _ hy => (first_partials ht hy a b).2) A
  have h₂ := differentiate (v := A) (a := a) hw hh
    (hn.mono fun _ hy => (first_partials ht hy a b).1) B
  rw [fderiv_neg, _root_.neg_apply, inner_neg_left] at h₁
  exact neg_eq_iff_eq_neg.mp (h₁.trans (((hh.of_le (Graph.JetBound.finite 2)).isSymmSndFDerivAt
    (by simp) A B).trans h₂.symm))

theorem velocity_bound (ht : t ∈ d.J) (hz : z.snd ≠ 0)
    (hV : jet 1 (d.velocity t) z ≤ L) (hW : jet 1 (d.force t) z ≤ L*ε)
    (a b : Space) :
    ‖fderiv ℝ (d.velocity t) z (WithLp.toLp 2 (a,b))‖ ≤ L*ε*‖a‖ + L*‖b‖ := by
  have hv : ‖fderiv ℝ (d.velocity t) z‖ ≤ L := by
    rw [← norm_iteratedFDeriv_one]
    exact (term le_rfl).trans hV
  have hw : ‖fderiv ℝ (d.force t) z‖ ≤ L*ε := by
    rw [← norm_iteratedFDeriv_one]
    exact (term le_rfl).trans hW
  have he : (WithLp.toLp 2 (a,b) : Pair) =
      WithLp.toLp 2 (a,0) + WithLp.toLp 2 (0,b) := by
    rw [← WithLp.toLp_add]
    simp
  rw [he,map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · let c := fderiv ℝ (d.velocity t) z (WithLp.toLp 2 (a,0))
    have hc : ‖fderiv ℝ (d.force t) z (WithLp.toLp 2 (0,c))‖ ≤ L*ε*‖c‖ := by
      simpa using (fderiv ℝ (d.force t) z).le_of_opNorm_le hw (WithLp.toLp 2 (0,c))
    rcases (norm_nonneg c).eq_or_lt with h|h
    · exact h.symm.trans_le (mul_nonneg ((norm_nonneg _).trans hw) (norm_nonneg _))
    apply le_of_mul_le_mul_left _ h
    change ‖c‖ * ‖c‖ ≤ _
    rw [← sq, ← real_inner_self_eq_norm_sq, cross ht hz a c]
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm ..).trans
      ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (by ring)))
  · simpa using (fderiv ℝ (d.velocity t) z).le_of_opNorm_le hv (WithLp.toLp 2 (0,b))

end Curvature.Exterior.Momentum
