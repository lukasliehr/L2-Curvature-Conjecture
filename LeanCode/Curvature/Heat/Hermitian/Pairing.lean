import Curvature.Heat.Hermitian.Classes

/-!
# Integral Hermitian pairing

For `st:fm039-1:closed-gradient-form`, real sections of the underlying
metric bundle suffice to prove integrability of both components. The
first-linear pairing in the text is mathlib's pairing in reverse order.
-/

open Filter MeasureTheory Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace Curvature.Heat.Hermitian.Coordinates

open Hilbert.Sections

attribute [local instance] InnerProductSpace.complexToReal

variable {M A : Type*} [TopologicalSpace M] {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)]
    {m : ℕ} (C : Coordinates A P m) [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} {s t : ∀ x, P x}

include C in
theorem integrable_inner (hs : MemL2 A μ s) (ht : MemL2 A μ t) :
    Integrable (fun x => ⟪s x,t x⟫_ℂ) μ := by
  refine Integrable.re_im_iff.mp ⟨(C.frame.classOf_pairing hs ht).1, ?_⟩
  refine (C.frame.classOf_pairing (C.mem_smul Complex.I hs) ht).1.congr (.of_forall fun x => ?_)
  change (⟪Complex.I • s x,t x⟫_ℂ).re = (⟪s x,t x⟫_ℂ).im
  rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]

private def rawInner (u v : C.Space μ) : ℂ :=
  ∫ x, ⟪C.representative u x, C.representative v x⟫_ℂ ∂μ

private theorem rawInner_classOf (hs : MemL2 A μ s) (ht : MemL2 A μ t) :
    C.rawInner (C.classOf hs) (C.classOf ht) = ∫ x, ⟪s x,t x⟫_ℂ ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [(C.represents_iff _ hs).mp rfl, (C.represents_iff _ ht).mp rfl] with x hx hx'
  rw [← hx, ← hx']

instance (μ : Measure M) : InnerProductSpace ℂ (C.Space μ) where
  inner := C.rawInner
  norm_sq_eq_re_inner q := by
    obtain ⟨s,hs,rfl⟩ := C.exists_classOf q
    rw [C.rawInner_classOf, ← integral_re (C.integrable_inner hs hs)]
    exact (real_inner_self_eq_norm_sq (C.frame.classOf hs)).symm.trans
      (C.frame.classOf_pairing hs hs).2.1
  conj_inner_symm u v := by
    unfold rawInner
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall fun _ => inner_conj_symm _ _)
  add_left u v w := by
    obtain ⟨s, hs, rfl⟩ := C.exists_classOf u
    obtain ⟨t, ht, rfl⟩ := C.exists_classOf v
    obtain ⟨r, hr, rfl⟩ := C.exists_classOf w
    rw [← C.classOf_add, C.rawInner_classOf, C.rawInner_classOf, C.rawInner_classOf,
      ← integral_add (C.integrable_inner hs hr) (C.integrable_inner ht hr)]
    exact integral_congr_ae (.of_forall fun _ => inner_add_left _ _ _)
  smul_left u v c := by
    obtain ⟨s,hs,rfl⟩ := C.exists_classOf u
    obtain ⟨t,ht,rfl⟩ := C.exists_classOf v
    rw [← C.classOf_smul, C.rawInner_classOf, C.rawInner_classOf, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => inner_smul_left _ _ _)

theorem classOf_pairing (hs : MemL2 A μ s) (ht : MemL2 A μ t) :
    Integrable (fun x => ⟪t x,s x⟫_ℂ) μ ∧
    ⟪C.classOf ht,C.classOf hs⟫_ℂ = (∫ x, ⟪t x,s x⟫_ℂ ∂μ) ∧
    (∫ x, ‖⟪t x,s x⟫_ℂ‖ ∂μ) ≤ ‖C.classOf hs‖ * ‖C.classOf ht‖ := by
  have hi := C.integrable_inner ht hs
  refine ⟨hi, C.rawInner_classOf ht hs, ?_⟩
  obtain ⟨hm, _, _, hb⟩ := holder_of_ae_le_mul (r := 1)
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1) hs.2 ht.2 hi.1 zero_le_one
    (.of_forall fun x => by
      rw [one_mul, norm_norm, norm_norm]
      exact (norm_inner_le_norm (t x) (s x)).trans_eq (mul_comm _ _))
  rw [C.classOf_norm, C.classOf_norm]
  rwa [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp, one_mul, eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hi.1] at hb

/-- The identification with the original real L² space preserves every class. -/
def realIso (μ : Measure M) : C.Space μ ≃ₗᵢ[ℝ] Hilbert.Sections.L2 C.frame μ where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c q := by
    obtain ⟨s,hs,rfl⟩ := C.exists_classOf q
    change (↑c : ℂ) • C.classOf hs = _
    rw [← C.classOf_smul]
    exact C.frame.classOf_smul c hs
  norm_map' _ := rfl

end Curvature.Heat.Hermitian.Coordinates
