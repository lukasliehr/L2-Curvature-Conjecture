import Curvature.Weighted.WeakCalculus.Product
import Curvature.Measure.Dilation

/-!
# Weak derivatives under a translated dilation

Scaling in `st:fm005-1:weak-calculus`. Translating the centre costs
nothing, and permits direct application to rescaled balls. The source
and target open sets are arbitrary, including the empty set.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped Distributions ContDiff Topology

noncomputable section

namespace Curvature.Weighted
open Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s : ℕ} {f g : X → E} {α : Index} {t : ℝ} (b : X)

/-- Preimage under the affine dilation. -/
def dilated (Ω : Region) (b : X) (t : ℝ) : Region :=
  ⟨(fun x => b + t • x) ⁻¹' (Ω : Set X), Ω.isOpen.preimage (by fun_prop)⟩

@[simp] theorem mem_dilated {x : X} : x ∈ dilated Ω b t ↔ b + t • x ∈ Ω := Iff.rfl

theorem dilation_quasi (Ω : Region) (ht : 0 < t) :
    Measure.QuasiMeasurePreserving (fun x => b + t • x) (vol (dilated Ω b t)) (vol Ω) := by
  refine ⟨by fun_prop, ?_⟩
  rw [vol, dilation_map_restrict volume b ht]
  exact Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono_set _ (image_preimage_subset _ _)))

omit [NormedSpace ℝ E] in
theorem LocalL2.dilate (hf : LocalL2 Ω f) (ht : 0 < t) :
    LocalL2 (dilated Ω b t) (fun x => f (b + t • x)) := by
  intro K hK hc
  have hm : MemLp f 2 ((volume.restrict K).map (fun x => b + t • x)) := by
    rw [dilation_map_restrict volume b ht]
    exact (hf _ (image_subset_iff.mpr hK) (hc.image (by fun_prop))).smul_measure
      ENNReal.ofReal_ne_top
  exact hm.comp_of_map (by fun_prop)

private def move (ht : 0 < t) : X ≃ₜ X :=
  (Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft b)

/-- Transport a test to the original open set. -/
def scaleTest (ht : 0 < t) (φ : 𝓓(dilated Ω b t, ℝ)) : 𝓓(Ω, ℝ) where
  toFun := φ ∘ (move b ht).symm
  contDiff' := by
    apply φ.contDiff.comp
    change ContDiff ℝ ∞ (fun x : X => t⁻¹ • (-b + x))
    fun_prop
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph _
  tsupport_subset' := by
    have hs : tsupport (φ ∘ (move b ht).symm) ⊆ (move b ht).symm ⁻¹' tsupport φ :=
      closure_minimal (fun _ hx => subset_closure hx)
        ((isClosed_tsupport _).preimage (move b ht).symm.continuous)
    intro x hx
    have hm : move b ht ((move b ht).symm x) ∈ Ω := φ.tsupport_subset (hs hx)
    rwa [Homeomorph.apply_symm_apply] at hm

@[simp] theorem scaleTest_apply (ht : 0 < t) (φ : 𝓓(dilated Ω b t, ℝ)) (x : X) :
    scaleTest b ht φ (b + t • x) = φ x :=
  congrArg φ ((move b ht).symm_apply_apply x)

theorem scaleTest_derivative (ht : 0 < t) (φ : 𝓓(dilated Ω b t, ℝ)) (vs : List X) (x : X) :
    testD vs φ x = t ^ vs.length * testD vs (scaleTest b ht φ) (b + t • x) := by
  induction vs generalizing x with
  | nil => simp
  | cons v vs ih =>
    let ψ := testD vs (scaleTest b ht φ)
    have h := ((((ψ.contDiff.differentiable (by simp)) (b + t • x)).hasFDerivAt.comp x
      (HasFDerivAt.const_add b ((t • ContinuousLinearMap.id ℝ X).hasFDerivAt))).const_smul
        (t ^ vs.length))
    have he : ⇑(testD vs φ) = t ^ vs.length • (ψ ∘ fun y => b + t • y) := funext ih
    rw [testD_cons, testD_cons, he, h.fderiv, List.length_cons, pow_succ]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, mul_assoc]
    rfl

theorem dilation_integral_global (ht : 0 < t) (f : X → E) :
    (∫ y, f (b + t • y)) = (t ^ finrank ℝ X)⁻¹ • ∫ x, f x := by
  change (∫ y, f (dilationEquiv b ht y)) = _
  rw [← integral_map_equiv, (dilation_preserving volume b ht).map_eq, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

theorem weak_dilate {vs : List X} (ht : 0 < t) (hf : LocalL2 Ω f) (hg : LocalL2 Ω g)
    (h : HasWeakDeriv volume Ω vs f g) :
    HasWeakDeriv volume (dilated Ω b t) vs (fun x => f (b + t • x))
      (fun x => t ^ vs.length • g (b + t • x)) := by
  refine ⟨(hf.dilate b ht).locallyIntegrable,
    ((hg.dilate b ht).smul_continuous continuousOn_const).locallyIntegrable, fun φ => ?_⟩
  let ψ := scaleTest b ht φ
  have hL : (fun y => φ y • t ^ vs.length • g (b + t • y)) =
      fun y => t ^ vs.length • (ψ (b + t • y) • g (b + t • y)) := by
    funext y
    rw [smul_comm, show ψ _ = φ y from scaleTest_apply b ht φ y]
  have hR : (fun y => testD vs φ y • f (b + t • y)) =
      fun y => t ^ vs.length • (testD vs ψ (b + t • y) • f (b + t • y)) := by
    funext y
    rw [scaleTest_derivative b ht, mul_smul]
  rw [hL, hR, integral_smul, integral_smul,
    dilation_integral_global b ht (fun x => ψ x • g x),
    dilation_integral_global b ht (fun x => testD vs ψ x • f x), h.equation]
  simp only [smul_smul, mul_comm, mul_left_comm]

theorem LocalSobolev.dilate (hf : LocalSobolev Ω s f) (ht : 0 < t) :
    LocalSobolev (dilated Ω b t) s (fun x => f (b + t • x)) := by
  refine ⟨hf.localL2.dilate b ht, fun a => ?_⟩
  obtain ⟨u, hu, hd⟩ := hf.exists_deriv a
  exact ⟨_, (hu.dilate b ht).smul_continuous continuousOn_const, weak_dilate b ht hf.localL2 hu hd⟩

theorem LocalSobolev.derivative_dilate [CompleteSpace E] (hf : LocalSobolev Ω s f)
    (ht : 0 < t) (hα : degree α ≤ s) :
    derivative (dilated Ω b t) α (fun x => f (b + t • x)) =ᵐ[vol (dilated Ω b t)]
      fun x => t ^ degree α • derivative Ω α f (b + t • x) := by
  apply derivative_unique
  simpa only [coordinateDirections_length, degree, HasWeakPartial] using
    weak_dilate b ht hf.localL2 (hf.partial_local hα) (hf.partial hα)

/-- Scaling about the origin. -/
theorem LocalSobolev.scale [CompleteSpace E] (hf : LocalSobolev Ω s f) (ht : 0 < t) :
    LocalSobolev (dilated Ω 0 t) s (fun x => f (t • x)) ∧ ∀ α, degree α ≤ s →
      derivative (dilated Ω 0 t) α (fun x => f (t • x)) =ᵐ[vol (dilated Ω 0 t)]
        fun x => t ^ degree α • derivative Ω α f (t • x) := by
  constructor
  · simpa only [zero_add] using hf.dilate 0 ht
  · intro a ha
    simpa only [zero_add] using hf.derivative_dilate 0 ht ha

end Curvature.Weighted
