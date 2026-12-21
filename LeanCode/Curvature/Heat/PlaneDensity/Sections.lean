import Curvature.Heat.Plane.TestClasses
import Curvature.Heat.PlaneDensity.Basis
import Curvature.Heat.PlaneDensity.Frame

/-!
# Compact test sections are dense in every finite Lᵖ

For `st:heat-a:form-domain`(2), the cutoff frame of real sections gives
complex bases in the fixed Borel model, including rank zero.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

namespace Curvature.Heat.Plane.BundleData

open Sobolev Hilbert.Sections

variable (B : BundleData) {c : ℝ} (P : Comparable c)

/-- A smooth complex coefficient can be handled using the two real
multipliers and the constant action of `i`. -/
theorem test_mul {g : X → ℂ} (hg : ContDiff ℝ ∞ g) (s : B.tests) :
    (fun x => g x • s.val x) ∈ B.tests := by
  have he : (fun x => g x • s.val x) =
      B.weight (fun x => (g x).re) s.val +
        Complex.I • B.weight (fun x => (g x).im) s.val := by
    funext x
    rw [Pi.add_apply, Pi.smul_apply, weight, weight, ← mul_smul,
      mul_comm Complex.I, ← add_smul, Complex.re_add_im]
  rw [he]
  exact B.tests.add_mem (B.test_weight (Complex.reCLM.contDiff.comp hg) s.property)
    (B.tests.smul_mem _ (B.test_weight (Complex.imCLM.contDiff.comp hg) s.property))

/-- The basis vectors are actual compact smooth tests. This permits
localization of a weak gradient with the same Borel coordinates. -/
theorem exists_encoded_frame (a : X) :
    ∃ U : Set X, IsOpen U ∧ a ∈ U ∧ ∃ t : Fin (finrank ℝ B.A) → B.tests,
      (∀ i x, ‖(t i).val x‖ ≤ 1) ∧
        ∀ x ∈ U, ∃ b : OrthonormalBasis (Fin (finrank ℝ B.A)) ℂ B.ModelC,
          ∀ i, b i = B.coords.encode (t i).val x := by
  obtain ⟨U,ho,ha,t,hb,hU⟩ := B.exists_frame_tests a
  refine ⟨U,ho,ha,t,hb,?_⟩
  intro x hx
  have hu : Orthonormal ℂ (fun i => B.coords.encode (t i).val x) := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    rw [B.encode,B.encode,LinearIsometryEquiv.inner_map_map]
    exact orthonormal_iff_ite.mp (hU x hx) i j
  have hc : Fintype.card (Fin (finrank ℝ B.A)) = finrank ℂ B.ModelC := by
    simp [ModelC,Complexified,Model]
  refine ⟨OrthonormalBasis.mk hu (hu.linearIndependent.span_eq_top_of_card_eq_finrank' hc).ge,
    fun i => ?_⟩
  rw [OrthonormalBasis.coe_mk]

variable (p : ℝ≥0∞)

/-- The basis at each point is expressed in precisely the Borel
coordinates used by the `Lp` classes. -/
theorem exists_testBasis (a : X) :
    Nonempty (TestBasis (Fin (finrank ℝ B.A)) (B.testClassLp P p).range a) := by
  obtain ⟨U,ho,ha,t,hb,hU⟩ := B.exists_encoded_frame a
  refine ⟨⟨U,ho,ha,fun i => B.coords.encode (t i).val,?_,?_,?_,?_⟩⟩
  · exact fun i => (Lp.memLp (B.testClassLp P p (t i))).1.congr (B.testClassLp_ae P p _)
  · intro i x
    rw [B.encode,LinearIsometryEquiv.norm_map]
    exact hb i x
  · exact hU
  · intro i g hg _
    let s : B.tests := ⟨_,B.test_mul hg (t i)⟩
    refine ⟨_,LinearMap.mem_range_self (B.testClassLp P p) s,?_⟩
    exact (B.testClassLp_ae P p s).trans (.of_eq (funext fun x => map_smul (B.iso x) _ _))

theorem test_dense [Fact (1 ≤ p)] (hp : p < ⊤) : DenseRange (B.testClassLp P p) :=
  TestBasis.dense (B.testClassLp P p).range hp.ne fun a => Classical.choice (B.exists_testBasis P p a)

end Curvature.Heat.Plane.BundleData
