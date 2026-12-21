import Curvature.Heat.Hermitian.Forms

/-!
# Compact smooth one-forms in the gradient target

For `st:fm039-1:closed-gradient-form`, calculate lengths locally in
smooth orthonormal frames to prove continuity, and use the Borel frame
to construct classes. The class map is real-linear for the density
argument. The classes themselves belong to the complex Hilbert space.
-/

open Filter MeasureTheory Bundle FiberBundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Curvature.Heat.Hermitian

open Hilbert.Sections

attribute [local instance] InnerProductSpace.complexToReal

variable {D H M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    (I : ModelWithCorners ℝ D H) [TopologicalSpace M] [ChartedSpace H M]
    {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {T P : M → Type*} [TopologicalSpace (TotalSpace E T)] [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)]
    [FiberBundle E T] [VectorBundle ℝ E T] [FiberBundle A P] [VectorBundle ℝ A P]

variable (E A T P) in
def formTests : Submodule ℝ (Form T P) where
  carrier := {Z | ContMDiff I (I.prod 𝓘(ℝ,E →L[ℝ] A)) ∞
    (fun x => TotalSpace.mk' (E →L[ℝ] A) x (Z x)) ∧ Supported Z}
  zero_mem' := ⟨contMDiff_zeroSection ℝ _, ∅, isCompact_empty, fun _ _ => rfl⟩
  add_mem' := by
    rintro Z W ⟨hZ,K,hK,hZ'⟩ ⟨hW,L,hL,hW'⟩
    refine ⟨hZ.add_section hW, K ∪ L, hK.union hL, fun x hx => ?_⟩
    rw [Pi.add_apply, hZ' x (fun y => hx (.inl y)), hW' x (fun y => hx (.inr y)), add_zero]
  smul_mem' := by
    rintro c Z ⟨hZ,K,hK,hZ'⟩
    refine ⟨hZ.const_smul_section (a := c), K, hK, fun x hx => ?_⟩
    rw [Pi.smul_apply, hZ' x hx, smul_zero]

variable [FiniteDimensional ℝ E] [ContMDiffVectorBundle ∞ E T I]
    [ht : IsContMDiffRiemannianBundle I ∞ E T]
    [hp : IsContMDiffRiemannianBundle I ∞ A P]
    {d m : ℕ} (C : Coordinates A P m) (U : Frame E T d)

include ht hp in
theorem formTest_norm (Z : formTests I E A T P) : Continuous (formNorm U Z.val) := by
  obtain ⟨g,hg,hge⟩ := hp.exists_contMDiff
  letI : IsContinuousRiemannianBundle A P := ⟨g,hg.continuous,hge⟩
  refine continuous_iff_continuousAt.mpr fun a => ?_
  let e := trivializationAt E T a
  let w := orthonormalizedFrame (e.localFrame (finBasis ℝ E))
  have hw : IsLocalFrameOn I E ∞ w e.baseSet ∧
      ∀ x ∈ e.baseSet, Orthonormal ℝ (fun i => w i x) :=
    orthonormalize_frame (e.isLocalFrameOn_localFrame_baseSet I ∞ (finBasis ℝ E))
  have hs : ContinuousOn (fun x => ∑ i, ‖Z.val x (w i x)‖ ^ 2) e.baseSet := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hc : ContinuousOn (fun x => TotalSpace.mk' A x (Z.val x (w i x))) e.baseSet :=
      Z.property.1.continuous.continuousOn.clm_bundle_apply (hw.1.contMDiffOn i).continuousOn
    have hi := ContinuousOn.inner_bundle (F := A) (b := id)
      (v := fun x => Z.val x (w i x)) (w := fun x => Z.val x (w i x)) hc hc
    simpa only [real_inner_self_eq_norm_sq] using! hi
  refine (hs.sqrt.congr ?_).continuousAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E T a))
  intro x hx
  let b := OrthonormalBasis.mk (hw.2 x hx) (hw.1.generating hx)
  have he : formNorm U Z.val x ^ 2 = ∑ i, ‖Z.val x (w i x)‖ ^ 2 := by
    simpa only [b, OrthonormalBasis.coe_mk] using formNorm_sq U Z.val x b
  simp only [← he, Real.sqrt_sq (show 0 ≤ formNorm U Z.val x from norm_nonneg _)]

variable [SecondCountableTopology M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [FiniteDimensional ℝ A] [T2Space M] (μ : Measure M) [IsLocallyFiniteMeasure μ]

include ht hp C in
theorem formTest_mem (Z : formTests I E A T P) : MemForm A U μ Z.val := by
  rw [memForm_iff C U]
  refine ⟨of_continuous Z.property.1.continuous,
    (formTest_norm I U Z).memLp_of_hasCompactSupport ?_⟩
  obtain ⟨K,hK,hZ⟩ := Z.property.2
  refine HasCompactSupport.intro hK (fun x hx => ?_)
  rw [← sq_eq_zero_iff, formNorm_sq U Z.val x (basis U x), hZ x hx]
  simp

def formTestClass : formTests I E A T P →ₗ[ℝ] C.FormSpace d μ where
  toFun Z := C.formClassOf U (formTest_mem I C U μ Z)
  map_add' Z W := C.formClassOf_add U (formTest_mem I C U μ Z) (formTest_mem I C U μ W)
    (formTest_mem I C U μ (Z+W))
  map_smul' c Z := C.formClassOf_smul U (c : ℂ) (formTest_mem I C U μ Z)
    (formTest_mem I C U μ (c • Z))

end Curvature.Heat.Hermitian
