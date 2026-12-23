import Curvature.Fourier.Background.Dominated
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Within derivatives and integration

The background facts of `st:PI-intro:background` for the slab calculus: dominated convergence, the
product rule for real and complex values, unique within derivatives with the recursion for the
classes `Cⁿ(K)`, the mean value inequality on convex sets and the rules for Bochner integrals.
All derivatives are real.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.SlabBackground

section Integration

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Item 3: dominated convergence, with the integrability of all functions. -/
theorem dominated_convergence {u : ℕ → A → E} {f : A → E} {g : A → ℝ} (hg : Integrable g μ)
    (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hb : ∀ n, ∀ᵐ a ∂μ, ‖u n a‖ ≤ g a)
    (hl : ∀ᵐ a ∂μ, Tendsto (fun n => u n a) atTop (𝓝 (f a))) :
    (∀ n, Integrable (u n) μ) ∧ Integrable f μ ∧
      Tendsto (fun n => ∫ a, u n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) :=
  have h := Fourier.dominated_integration hu hl hg hb
  ⟨h.1,h.2.1,tendsto_integral_of_dominated_convergence g hu hg hb hl⟩

omit [NormedSpace ℝ E] in
/-- Item 3: a dominated almost everywhere strongly measurable function is integrable. -/
theorem integrable_of_bound {V : A → E} {g : A → ℝ} (hg : Integrable g μ)
    (hV : AEStronglyMeasurable V μ) (hb : ∀ᵐ a ∂μ, ‖V a‖ ≤ g a) : Integrable V μ := hg.mono' hV hb

variable [CompleteSpace E] [CompleteSpace F]

/-- Item 9: continuous real linear maps commute with the integral. -/
theorem integral_linear (L : E →L[ℝ] F) {V : A → E} (hV : Integrable V μ) :
    ∫ a, L (V a) ∂μ = L (∫ a, V a ∂μ) := L.integral_comp_comm hV

omit [CompleteSpace E] in
/-- Item 9: sums, differences and real multiples pass under the integral. -/
theorem integral_algebra {V W : A → E} (hV : Integrable V μ) (hW : Integrable W μ) (c : ℝ) :
    ∫ a, (V a + W a) ∂μ = (∫ a, V a ∂μ) + ∫ a, W a ∂μ ∧
      ∫ a, (V a - W a) ∂μ = (∫ a, V a ∂μ) - ∫ a, W a ∂μ ∧
      ∫ a, c • V a ∂μ = c • ∫ a, V a ∂μ :=
  ⟨integral_add hV hW,integral_sub hV hW,hV.integral_smul c⟩

omit [CompleteSpace E] in
/-- Item 9: the bound of the totalized integral, for every function. -/
theorem norm_integral_le (V : A → E) : ‖∫ a, V a ∂μ‖ ≤ ∫ a, ‖V a‖ ∂μ :=
  norm_integral_le_integral_norm V

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Item 9: integrability of the norm. -/
theorem integrable_iff_norm {V : A → E} (hV : AEStronglyMeasurable V μ) :
    Integrable V μ ↔ Integrable (fun a => ‖V a‖) μ := (integrable_norm_iff hV).symm

end Integration

section Calculus

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {K : Set E} {x : E}

/-- Item 4: the product rule within a set for real or complex values and real derivatives. -/
theorem product_rule {𝕜 : Type*} [RCLike 𝕜] {f g : E → 𝕜} {L M : E →L[ℝ] 𝕜}
    (hf : HasFDerivWithinAt f L K x) (hg : HasFDerivWithinAt g M K x) :
    HasFDerivWithinAt (fun y => f y * g y) (f x • M + g x • L) K x ∧
      ∀ v, (f x • M + g x • L) v = f x * M v + g x * L v := ⟨hf.mul hg,fun _ => rfl⟩

/-- Item 4: phases have modulus one. -/
theorem norm_phase (t : ℝ) : ‖Complex.exp ((t:ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

/-- Item 7: the sets on which within derivatives are unique. -/
theorem unique_sets : (∀ a b : ℝ, a < b → UniqueDiffOn ℝ (Icc a b)) ∧
    (∀ U : Set E, IsOpen U → UniqueDiffOn ℝ U) ∧
    (∀ (A : Set E) (B : Set F), UniqueDiffOn ℝ A → UniqueDiffOn ℝ B → UniqueDiffOn ℝ (A ×ˢ B)) ∧
    ∀ A : Set E, Convex ℝ A → (interior A).Nonempty → UniqueDiffOn ℝ A :=
  ⟨fun _ _ => uniqueDiffOn_Icc,fun _ => IsOpen.uniqueDiffOn,fun _ _ hA hB => hA.prod hB,
    fun _ => uniqueDiffOn_convex⟩

/-- Item 7: the recursion for the classes `Cⁿ(K)`. -/
theorem contDiffOn_succ {f : E → F} (hK : UniqueDiffOn ℝ K) (n : ℕ) :
    ContDiffOn ℝ (n+1) f K ↔ (∀ x ∈ K, DifferentiableWithinAt ℝ f K x) ∧
      ContDiffOn ℝ n (fderivWithin ℝ f K) K := by
  rw [contDiffOn_succ_iff_fderivWithin hK]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun hn => absurd hn (by simp),h.2⟩⟩

/-- Item 7: order zero, restriction and the local criterion. -/
theorem contDiffOn_rules (f : E → F) : (ContDiffOn ℝ 0 f K ↔ ContinuousOn f K) ∧
    (∀ (n : ℕ) (B : Set E), ContDiffOn ℝ n f K → B ⊆ K → ContDiffOn ℝ n f B) ∧
    ∀ n : ℕ, (∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ n f (K ∩ U)) → ContDiffOn ℝ n f K :=
  ⟨contDiffOn_zero,fun _ _ h => h.mono,fun _ => contDiffOn_of_locally_contDiffOn⟩

/-- Item 7: the within derivative on a neighborhood within K. -/
theorem fderivWithin_near {f : E → F} {B : Set E} (hB : B ∈ 𝓝[K] x)
    (hK : UniqueDiffWithinAt ℝ K x) (hf : DifferentiableWithinAt ℝ f B x) :
    fderivWithin ℝ f K x = fderivWithin ℝ f B x := fderivWithin_of_mem_nhdsWithin hB hK hf

/-- Item 7: the chain rule within sets. -/
theorem chain_rule {f : E → F} {g : F → H} {L : E →L[ℝ] F} {M : F →L[ℝ] H} {B : Set F}
    (hf : HasFDerivWithinAt f L K x) (hg : HasFDerivWithinAt g M B (f x)) (hm : f '' K ⊆ B) :
    HasFDerivWithinAt (g ∘ f) (M.comp L) K x := hg.comp x hf (image_subset_iff.mp hm)

/-- Item 8: the mean value inequality relative to a fixed linear map. -/
theorem mean_value {f : E → F} {D : E → E →L[ℝ] F} (hK : Convex ℝ K)
    (hf : ∀ z ∈ K, HasFDerivWithinAt f (D z) K z) {L : E →L[ℝ] F} {c : ℝ}
    (hc : ∀ z ∈ K, ‖D z - L‖ ≤ c) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖f y - f x - L (y - x)‖ ≤ c * ‖y - x‖ :=
  hK.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf hc hx hy

/-- Item 10: the operators from `ℝᵈ` to a Banach space form a Banach space. -/
theorem operators_complete [CompleteSpace F] (d : ℕ) :
    CompleteSpace (EuclideanSpace ℝ (Fin d) →L[ℝ] F) := inferInstance

end Calculus

end Curvature.Optical.SlabBackground
