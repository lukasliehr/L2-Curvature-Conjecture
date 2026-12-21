import Curvature.Heat.PlaneDensity.Sections

/-!
# Smooth compact density for both bundles

Part (2) of `st:heat-a:form-domain`. For one-form valued sections, a
single orthonormal covector slot with a compact smooth section in that
slot is again a compact smooth test. The resulting local basis in the
Hilbert sum gives density with respect to the same geometric measure.
-/

open Filter MeasureTheory Module
open scoped ENNReal

noncomputable section

namespace Curvature.Heat.Plane.BundleData

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    (p : ℝ≥0∞)

theorem exists_formTestBasis (a : X) :
    Nonempty (TestBasis (Σ _ : Fin 2, Fin (finrank ℝ B.A))
      (B.formTestClassLp P p).range a) := by
  obtain ⟨L⟩ := B.exists_testBasis P p a
  let w (j : Σ _ : Fin 2, Fin (finrank ℝ B.A)) (x : X) : Rows B.ModelC :=
    PiLp.single 2 j.1 (L.w j.2 x)
  refine ⟨⟨L.U,L.isOpen,L.mem,w,?_,?_,?_,?_⟩⟩
  · intro j
    have hs : Isometry (fun z : B.ModelC => (PiLp.single 2 j.1 z : Rows B.ModelC)) :=
      fun x y => PiLp.edist_single_same 2 (fun _ : Fin 2 => B.ModelC) j.1 x y
    exact hs.continuous.comp_aestronglyMeasurable (L.measurable j.2)
  · intro j x
    dsimp only [w]
    rw [PiLp.norm_single]
    exact L.bound j.2 x
  · intro x hx
    obtain ⟨b,hb⟩ := L.basis x hx
    refine ⟨Pi.orthonormalBasis (fun _ : Fin 2 => b),fun j => ?_⟩
    rw [Pi.orthonormalBasis_apply,hb]
  · intro j g hg hk
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := L.tests j.2 g hg hk
    obtain ⟨z,hz⟩ := B.form_single P j.1 t
    refine ⟨_,LinearMap.mem_range_self (B.formTestClassLp P p) z,?_⟩
    apply (B.formTestClassLp_ae P p z).trans
    filter_upwards [(B.testClassLp_ae P p t).symm.trans ht] with x hx
    rw [hz,hx]
    apply PiLp.ext
    intro i
    by_cases h : i = j.1 <;> simp [w,h]

variable [Fact (1 ≤ p)]

theorem formTest_dense (hp : p < ⊤) : DenseRange (B.formTestClassLp P p) :=
  TestBasis.dense (B.formTestClassLp P p).range hp.ne fun a =>
    Classical.choice (B.exists_formTestBasis P p a)

theorem compact_test_density (hp : p < ⊤) :
    DenseRange (B.testClassLp P p) ∧ DenseRange (B.formTestClassLp P p) :=
  ⟨B.test_dense P p hp,B.formTest_dense P p hp⟩

end Curvature.Heat.Plane.BundleData
