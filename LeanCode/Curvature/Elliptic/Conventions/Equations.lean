import Curvature.Elliptic.Conventions.Basic

/-!
# Distributional equations on an open set

All tests are real, and the integrals use the restriction to the given
open set. Local integrability is included for every product in the
divergence equation. The Laplace equation itself needs no prior gradient.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Distributions Matrix.Norms.Frobenius

namespace Curvature.Elliptic

open Sobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def testLaplacian {U : Region} (φ : Test U) : Test U := ∑ i : Index, testD [axis i, axis i] φ

def testDivergence {U : Region} (G : Field (Form V)) (φ : Test U) : V :=
  ∑ i : Index, ∫ x, testD [axis i] φ x • G x i ∂vol U

def testFlux {U : Region} (q : Field Mat) (D : Field (Form V)) (φ : Test U) : V :=
  ∑ i : Index, ∑ j : Index, ∫ x, testD [axis i] φ x • (q x i j • D x j) ∂vol U

structure SourceData (U : Region) (G : Field (Form V)) (f : Field V) : Prop where
  vector : ∀ i, LocallyIntegrableOn (fun x ↦ G x i) U volume
  scalar : LocallyIntegrableOn f U volume

/-- The equation div(q Du) = div G + f. -/
structure DivergenceForm (U : Region) (q : Field Mat) (u : Field V)
    (G : Field (Form V)) (f : Field V) : Prop extends SourceData U G f where
  measurable : ∀ i j, Measurable ((U : Set Point).restrict (fun x ↦ q x i j))
  flux : ∃ D : Field (Form V), WeakGradient U u D ∧
    (∀ i j, LocallyIntegrableOn (fun x ↦ q x i j • D x j) U volume) ∧
    ∀ φ : Test U, testFlux q D φ = testDivergence G φ - ∫ x, φ x • f x ∂vol U

/-- The equation Δu = div G + f, with both derivatives placed on the test. -/
structure LaplaceEquation (U : Region) (u : Field V)
    (G : Field (Form V)) (f : Field V) : Prop extends SourceData U G f where
  value : LocallyIntegrableOn u U volume
  equation : ∀ φ : Test U, (∫ x, testLaplacian φ x • u x ∂vol U) =
    -testDivergence G φ + ∫ x, φ x • f x ∂vol U

variable {U : Region} {q : Field Mat} {u f : Field V} {D G : Field (Form V)}

theorem flux_identity (D : Field (Form V)) (φ : Test U) :
    testFlux (fun _ ↦ 1) D φ = testDivergence D φ := by
  unfold testFlux testDivergence
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.one_apply_ne hj.symm]
  · simp

theorem laplace_parts (hu : WeakGradient U u D) (φ : Test U) :
    (∫ x, testLaplacian φ x • u x ∂vol U) = -testDivergence D φ := by
  have he (x : Point) : testLaplacian φ x • u x =
      ∑ i : Index, testD [axis i, axis i] φ x • u x := by
    rw [testLaplacian]
    simp only [sum_apply,Finset.sum_smul]
  simp_rw [he]
  have hi (i : Index) (_ : i ∈ Finset.univ) :
      Integrable (fun x ↦ testD [axis i,axis i] φ x • u x) (vol U) :=
    (integrable_test_smul hu.1 _).mono_measure Measure.restrict_le_self
  rw [integral_finsetSum _ hi, testDivergence, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partial_equation (hu.2 i), neg_neg]
  rfl

theorem divergence_identity_iff (hu : WeakGradient U u D) :
    DivergenceForm U (fun _ ↦ 1) u G f ↔ LaplaceEquation U u G f := by
  constructor
  · rintro ⟨h,_,D',hD',_,he⟩
    refine ⟨h,hu.1,fun φ ↦ ?_⟩
    have hh := he φ
    rw [flux_identity] at hh
    rw [laplace_parts hD',hh]
    abel
  · intro h
    refine ⟨h.toSourceData,fun _ _ ↦ measurable_const,D,hu,fun i j ↦ ?_,fun φ ↦ ?_⟩
    · exact (hu.2 j).target.smul ((1 : Mat) i j)
    · have hh := h.equation φ
      rw [laplace_parts hu] at hh
      rw [flux_identity, ← neg_inj, hh]
      abel

theorem divergence_flux [CompleteSpace V] (h : DivergenceForm U q u G f)
    (hu : WeakGradient U u D) (φ : Test U) :
    testFlux q D φ = testDivergence G φ - ∫ x, φ x • f x ∂vol U := by
  obtain ⟨D',hD',_,he⟩ := h.flux
  rw [← he φ]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ integral_congr_ae
    ((hu.unique hD').mono fun _ hx ↦ by dsimp only; rw [hx])

end Curvature.Elliptic
