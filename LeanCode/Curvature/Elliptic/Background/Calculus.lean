import Curvature.Calculus.Cutoff
import Curvature.Calculus.Interval
import Curvature.Calculus.SmoothLimits
import Curvature.Analysis.Leibniz
import Curvature.Hilbert.ImplicitGraph
import Curvature.Hilbert.Inverse
import Curvature.Weighted.WeakCalculus.Classical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Normed calculus and Hilbert duality

Part 2, Remark 7.1 (`st:elliptic:background`), items B9–B15.
All smoothness assertions on sets are relative to the indicated set.
For the inverse function theorem the forward field needs smoothness
at just the specified point. The coercive form need not be symmetric.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff RealInnerProductSpace

namespace Curvature.Elliptic

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Evaluation and uniqueness use the same representing vector. -/
theorem riesz_isometry (ℓ : StrongDual ℝ H) :
    let R := InnerProductSpace.toDual ℝ H
    Function.Surjective R ∧ (∀ v w, R v w = ⟪v,w⟫) ∧
    ‖R.symm ℓ‖ = ‖ℓ‖ ∧ (∀ w, ℓ w = ⟪R.symm ℓ, w⟫) ∧
      ∀ v, (∀ w, ℓ w = ⟪v,w⟫) → v = R.symm ℓ := by
  intro R
  refine ⟨R.surjective, fun _ _ ↦ InnerProductSpace.toDual_apply_apply,
    R.symm.norm_map _, fun w ↦ ?_, fun v hv ↦ ?_⟩
  · exact DFunLike.congr_fun (R.apply_symm_apply ℓ).symm w
  · apply R.injective
    rw [R.apply_symm_apply]
    exact ContinuousLinearMap.ext fun w ↦ (hv w).symm

theorem coercive_isomorphism {M α : ℝ} (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (ha : ∀ v w, |a v w| ≤ M * ‖v‖ * ‖w‖)
    (hα : 0 < α) (h : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) :
    ∃ T : H ≃L[ℝ] StrongDual ℝ H, (∀ v w, T v w = a v w) ∧
      ‖T.symm.toContinuousLinearMap‖ ≤ 1 / α := by
  obtain ⟨T, he⟩ := Hilbert.formOperator_equiv a ha hα h
  obtain ⟨S, -, hl, -, -, hs⟩ := Hilbert.coercive_inverse a ha hα h
  have ht : T.symm.toContinuousLinearMap = S := by
    apply ContinuousLinearMap.ext
    intro ℓ
    apply T.injective
    change T (T.symm ℓ) = T (S ℓ)
    rw [T.apply_symm_apply]
    have h' := DFunLike.congr_fun hl ℓ
    rw [← he] at h'
    exact h'.symm
  refine ⟨T, fun v w ↦ ?_, by rwa [ht, one_div]⟩
  exact DFunLike.congr_fun (DFunLike.congr_fun he v) w

end Hilbert

variable {E F G Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem convex_increment {f : E → F} {C : Set E} {L : ℝ} (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) (hb : ∀ x ∈ C, ‖fderiv ℝ f x‖ ≤ L)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) : ‖f y - f x‖ ≤ L * ‖y-x‖ :=
  hc.norm_image_sub_le_of_norm_fderiv_le hf hb hx hy

theorem zero_extension_derivative {f : E → F} {C U : Set E} (ho : IsOpen U) (h : C ⊆ U)
    {x : E} (hx : x ∈ C) :
    fderiv ℝ (U.indicator f) x = fderiv ℝ f x :=
  (eqOn_indicator.eventuallyEq_of_mem (ho.mem_nhds (h hx))).fderiv_eq

theorem smooth_inverse [CompleteSpace E] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (A : E ≃L[ℝ] F) (ha : HasFDerivAt f (A : E →L[ℝ] F) x) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let H := hf.toOpenPartialHomeomorph f ha hn
    ⇑H = f ∧ x ∈ H.source ∧ f x ∈ H.target ∧
    EqOn H.symm (hf.localInverse ha hn) H.target ∧ ContDiffAt ℝ ∞ H.symm (f x) := by
  intro hn H
  exact ⟨hf.toOpenPartialHomeomorph_coe ha hn, hf.mem_toOpenPartialHomeomorph_source ha hn,
    hf.image_mem_toOpenPartialHomeomorph_target ha hn, fun _ _ ↦ rfl, hf.to_localInverse ha hn⟩

theorem bilinear_smooth_and_bounded (b : E →ₗ[ℝ] F →ₗ[ℝ] G) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ v w, ‖b v w‖ ≤ C * ‖v‖ * ‖w‖) :
    let B := b.mkContinuous₂ C hb
    ‖B‖ ≤ C ∧ (∀ v, ‖B v‖ ≤ C * ‖v‖) ∧
      ContDiff ℝ ∞ (fun p : E × F ↦ b p.1 p.2) := by
  intro B
  have h : ‖B‖ ≤ C := b.mkContinuous₂_norm_le hc hb
  exact ⟨h, B.le_of_opNorm_le h, B.isBoundedBilinearMap.contDiff⟩

theorem derivative_rules {x : E} {f g : E → F} {A B : E →L[ℝ] F}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B x) (L : F →L[ℝ] G) :
    HasFDerivAt (f+g) (A+B) x ∧ HasFDerivAt L L (f x) ∧
    HasFDerivAt (L ∘ f) (L.comp A) x ∧
    ∀ (u : F → G) (D : F →L[ℝ] G), HasFDerivAt u D (f x) →
      HasFDerivAt (u ∘ f) (D.comp A) x :=
  ⟨hf.add hg, L.hasFDerivAt, L.hasFDerivAt.comp x hf,
    fun _ _ h ↦ h.comp x hf⟩

theorem bilinear_derivative {f : E → F} {g : E → G} {x : E} {A : E →L[ℝ] F} {B : E →L[ℝ] G}
    (P : F →L[ℝ] G →L[ℝ] Z) (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B x) :
    ∃ T : E →L[ℝ] Z, HasFDerivAt (fun y ↦ P (f y) (g y)) T x ∧
      ∀ v, T v = P (A v) (g x) + P (f x) (B v) :=
  ⟨_, P.hasFDerivAt_of_bilinear hf hg, fun _ ↦ add_comm _ _⟩

theorem smooth_rules {f g : E → F} {u : F → G} {v : E → G} {k : ℕ∞ω}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v)
    (L : F →L[ℝ] G) (P : F →L[ℝ] G →L[ℝ] Z) :
    ContDiff ℝ k (f+g) ∧ ContDiff ℝ k L ∧ ContDiff ℝ k (u ∘ f) ∧
      ContDiff ℝ k (fun x ↦ P (f x) (v x)) :=
  ⟨hf.add hg, L.contDiff, hu.comp hf, (P.contDiff.comp hf).clm_apply hv⟩

theorem smooth_rules_on {f g : E → F} {u : F → G} {v : E → G} {k : ℕ∞ω}
    {U : Set E} {V : Set F} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U)
    (hu : ContDiffOn ℝ k u V) (hv : ContDiffOn ℝ k v U) (hm : MapsTo f U V)
    (P : F →L[ℝ] G →L[ℝ] Z) :
    ContDiffOn ℝ k (f+g) U ∧ ContDiffOn ℝ k (u ∘ f) U ∧ ContDiffOn ℝ k (fun x ↦ P (f x) (v x)) U :=
  ⟨hf.add hg, hu.comp hf hm, (P.contDiff.comp_contDiffOn hf).clm_apply hv⟩

theorem curve_sum {I : Set ℝ} {x : ℝ} {f g : ℝ → E} {a b : E}
    (hf : HasDerivWithinAt f a I x) (hg : HasDerivWithinAt g b I x) :
    HasDerivWithinAt (f+g) (a+b) I x := hf.add hg

end Curvature.Elliptic
