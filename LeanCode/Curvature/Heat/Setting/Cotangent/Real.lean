import Curvature.Heat.Setting.Cotangent.Conjugation
import Curvature.Heat.Setting.Integration

/-!
# Real restriction of the covector operations

The negative trace on the form domain intertwines conjugations.
The energy of a real covector is the integral of the real fibre
pairing, computed on the same representatives as in the complex case.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate Topology Manifold Bundle ContDiff
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace Conjugation
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (C : Conjugation H) (D : Conjugation G)

def restrictMap (L : G →L[ℂ] H) (h : ∀ x, C.J (L x) = L (D.J x)) :
    D.fixed →L[ℝ] C.fixed :=
  ((L.restrictScalars ℝ).comp D.fixed.subtypeL).codRestrict C.fixed fun x =>
    (h x.val).trans (congrArg L x.property)

theorem restrictMap_apply (L : G →L[ℂ] H) (h : ∀ x, C.J (L x) = L (D.J x))
    (v : D.fixed) : (C.restrictMap D L h v).val = L v.val := rfl
end Conjugation

namespace Plane.BundleData
open Sobolev Complexified

set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable (B : BundleData) {c : ℝ} (P : Comparable c)


theorem starGradient_conjugate (w : (B.formGraph P).Domain) :
    (B.sectionConj P).J (B.starGradient P w) =
      B.starGradient P ((B.covectorReflection P).conjugation.J w) := by
  apply ((B.testGraph P).iota_dense (B.test_dense P 2 (by simp))).eq_of_inner_left ℂ
  intro t
  obtain ⟨u,rfl⟩ := (B.reflectionData P).conjugation.involutive.surjective t
  refine ((B.sectionConj P).inner _ _).trans ?_
  rw [← B.closed_parts P u w,← B.closed_parts]
  exact ((B.covectorConj P).inner _ _).symm

abbrev realStarGradient :=
  (B.sectionConj P).restrictMap (B.covectorReflection P).conjugation (B.starGradient P)
    (B.starGradient_conjugate P)

theorem starGradient_fixed (w : B.realV₁ P) :
    B.starGradient P w.val ∈ (B.sectionConj P).fixed :=
  (B.starGradient_conjugate P w.val).trans (congrArg (B.starGradient P) w.property)

theorem integrated_real₁ (u v : B.realV₁ P) :
    ((B.formClosed P).q u.val v.val).re =
      ∫ x, (P.twoPair x (B.tensorRep P ((B.formGraph P).gradient u.val) x)
        (B.tensorRep P ((B.formGraph P).gradient v.val) x)).re ∂P.μ := by
  rw [B.integrated_energy₁]
  exact (integral_re (B.tensor_pair P _ _).1).symm

end Plane.BundleData
end Curvature.Heat
