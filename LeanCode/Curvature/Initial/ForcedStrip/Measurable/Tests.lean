import Curvature.Initial.ForcedStrip.Norms.Fourier
import Curvature.Sobolev.Duality
import Curvature.Sobolev.Operators

/-!
# Closed norm tests for the horizontal Sobolev scale

Lemma `st:fb062-2:leaf-measurability`. Compact smooth tests detect
the exact bound by duality at the opposite order. The extension
argument allows a zero bound and requires no a priori membership.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Initial.ForcedStrip.Measurable
open Parabolic.Graph (Plane)
open Sobolev (Hs)
open Sobolev.VectorDistribution (Test schwartz complexInjection_apply L1Loc)
open Norms (Horizontal Represents size)

def testMap (b : ℝ) : Test 2 ℂ →ₗ[ℂ] Horizontal b :=
  (Hs.ofSchwartz b).toLinearMap.comp schwartz

theorem dense (b : ℝ) : DenseRange (testMap b) := by
  refine (Norms.tests_dense b).mono ?_
  rintro _ ⟨φ,hφ,rfl⟩
  let ψ : Test 2 ℂ := ⟨φ,φ.smooth ⊤,hφ,subset_univ _⟩
  have he : schwartz ψ = φ := by ext; rfl
  exact ⟨ψ,congrArg (Hs.ofSchwartz b) he⟩

variable {f : Plane → ℂ} {b M : ℝ}

def testing (hf : LocallyIntegrable f volume) : Test 2 ℂ →ₗ[ℂ] ℂ where
  toFun := (L1Loc.injection (L1Loc.ofFunction ℂ hf)).val
  map_add' := (L1Loc.injection (L1Loc.ofFunction ℂ hf)).property.add
  map_smul' := (L1Loc.injection (L1Loc.ofFunction ℂ hf)).property.smul

theorem testing_apply (hf : LocallyIntegrable f volume) (φ : Test 2 ℂ) :
    testing hf φ = ∫ y, φ y * f y :=
  L1Loc.injection_ofFunction ℂ hf φ

private theorem opposite (hf : LocallyIntegrable f volume) (hM : 0 ≤ M) :
    size (-b) f ≤ ENNReal.ofReal M ↔
      ∀ φ : Test 2 ℂ, ‖∫ y, φ y * f y‖ ≤ M * ‖testMap b φ‖ := by
  constructor
  · intro h φ
    obtain ⟨u,hu⟩ := Norms.finite_iff.mp (h.trans_lt ENNReal.ofReal_lt_top).ne
    rw [hu.size_eq,← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hM] at h
    rw [← hu.action,← Hs.bilinearDuality_action]
    exact (Hs.bilinearDuality b 2 u).le_of_opNorm_le
      ((LinearIsometryEquiv.norm_map _ u).trans_le h) (testMap b φ)
  · intro h
    have hh (φ) : ‖testing hf φ‖ ≤ M * ‖testMap b φ‖ := by rw [testing_apply]; exact h φ
    let T := (testing hf).extendOfNorm (testMap b)
    have hT : ‖T‖ ≤ M := LinearMap.opNorm_extendOfNorm_le (dense b) hM hh
    let u := (Hs.bilinearDuality b 2).symm T
    have hu : Represents f u := by
      refine ⟨hf,Subtype.ext (funext fun φ => ?_)⟩
      rw [complexInjection_apply,← Hs.bilinearDuality_action]
      change Hs.bilinearDuality b 2 ((Hs.bilinearDuality b 2).symm T) (testMap b φ) = testing hf φ
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact LinearMap.extendOfNorm_eq (dense b) ⟨M,hh⟩ φ
    rw [hu.size_eq,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (((Hs.bilinearDuality b 2).symm.norm_map _).trans_le hT)

theorem sublevel (hf : LocallyIntegrable f volume) (hM : 0 ≤ M) (b : ℝ) :
    size b f ≤ ENNReal.ofReal M ↔
      ∀ φ : Test 2 ℂ, ‖∫ y, φ y * f y‖ ≤ M * ‖testMap (-b) φ‖ := by
  simpa only [neg_neg] using opposite (b := -b) hf hM

end Curvature.Initial.ForcedStrip.Measurable
