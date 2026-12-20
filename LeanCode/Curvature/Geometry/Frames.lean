import Curvature.Geometry.Frames.Plane
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Smooth orthonormalization on the entire frame domain

The bundle statement in Lemma 90.12 (`st:xb-136:frames-jacobian`).
The metric is the smooth family of fibre inner products given by
`IsContMDiffRiemannianBundle`. We run the ordinary Gram–Schmidt algorithm
in each fibre, proving smoothness inductively for the orthogonal sections
before normalization. No shrinkage of the original set is needed.
-/

open Bundle InnerProductSpace
open scoped Bundle ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {k : ℕ∞ω} [IsContMDiffRiemannianBundle I k F V]
    {U : Set M} {s : (x : M) → V x}

/-- Norm of a nowhere-zero smooth section, on precisely its given set. -/
theorem contMDiffOn_section_norm
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) k (fun x => TotalSpace.mk' F x (s x)) U)
    (hne : ∀ x ∈ U, s x ≠ 0) : ContMDiffOn I 𝓘(ℝ) k (fun x => ‖s x‖) U := by
  have hsq : ContMDiffOn I 𝓘(ℝ) k (fun x => ‖s x‖ ^ 2) U := by
    simpa only [real_inner_self_eq_norm_sq] using!
      (ContMDiffOn.inner_bundle (b := id) (v := s) (w := s) hs hs)
  have he (x : M) : Real.sqrt (‖s x‖ ^ 2) = ‖s x‖ := Real.sqrt_sq (norm_nonneg _)
  rw [← funext he]
  intro x hx
  have hd : ContDiffAt ℝ k Real.sqrt (‖s x‖ ^ 2) :=
    contDiffAt_id.sqrt (pow_ne_zero _ (norm_ne_zero_iff.mpr (hne x hx)))
  exact hd.comp_contMDiffWithinAt (f := fun x => ‖s x‖ ^ 2) (hsq x hx)

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    {v : ι → (x : M) → V x}

/-- The unnormalized Gram–Schmidt sections are smooth, including on an
empty domain and for any finite ordered frame index type. -/
theorem contMDiffOn_gramSchmidt (hv : IsLocalFrameOn I F k v U) (i : ι) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) k
      (fun x => TotalSpace.mk' F x (gramSchmidt ℝ (v · x) i)) U := by
  apply wellFounded_lt.induction i
  intro i ih
  let w (j : ι) (x : M) := gramSchmidt ℝ (v · x) j
  let coeff (j : ι) (x : M) := ⟪w j x, v i x⟫ / ‖w j x‖ ^ 2
  have hstep (x : M) : gramSchmidt ℝ (v · x) i =
      v i x - ∑ j ∈ Finset.Iio i, coeff j x • w j x := by
    rw [gramSchmidt_def]
    simp only [Submodule.starProjection_singleton]
    rfl
  simp only [hstep]
  apply (hv.contMDiffOn i).sub_section
  apply ContMDiffOn.sum_section (t := fun j x => coeff j x • w j x)
  intro j hj
  have hw : ContMDiffOn I (I.prod 𝓘(ℝ, F)) k
      (fun x => TotalSpace.mk' F x (w j x)) U := ih j (Finset.mem_Iio.mp hj)
  have hn (x : M) (hx : x ∈ U) : w j x ≠ 0 :=
    gramSchmidt_ne_zero j (hv.linearIndependent hx)
  have hnum := ContMDiffOn.inner_bundle (b := id) (v := w j) (w := v i) hw (hv.contMDiffOn i)
  have hden := (contMDiffOn_section_norm hw hn).pow 2
  have hc : ContMDiffOn I 𝓘(ℝ) k (coeff j) U :=
    hnum.div₀ hden fun x hx => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn x hx))
  exact hc.smul_section hw

/-- Apply normalization in each actual fibre of the bundle. -/
def orthonormalizedFrame (v : ι → (x : M) → V x) (i : ι) (x : M) : V x :=
  gramSchmidtNormed ℝ (v · x) i

/-- **Lemma 90.12** (`st:xb-136:frames-jacobian`), orthonormalization.
Take `k = ∞` for smooth sections and `ι = Fin n` for rank `n`, including zero. -/
theorem orthonormalize_frame (hv : IsLocalFrameOn I F k v U) :
    IsLocalFrameOn I F k (orthonormalizedFrame v) U ∧
    ∀ x ∈ U, Orthonormal ℝ (orthonormalizedFrame v · x) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => gramSchmidtNormed_orthonormal (hv.linearIndependent hx)⟩
  · intro x hx
    exact gramSchmidtNormed_linearIndependent (hv.linearIndependent hx)
  · intro x hx
    change ⊤ ≤ Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ (v · x)))
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
    exact hv.generating hx
  · intro i
    have hw := contMDiffOn_gramSchmidt hv i
    have hn (x : M) (hx : x ∈ U) : gramSchmidt ℝ (v · x) i ≠ 0 :=
      gramSchmidt_ne_zero i (hv.linearIndependent hx)
    have h := (contMDiffOn_section_norm hw hn).inv₀ fun x hx => norm_ne_zero_iff.mpr (hn x hx)
    exact h.smul_section hw

end Curvature
