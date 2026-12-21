import Curvature.Heat.Setting.Cotangent.Trace
import Curvature.Heat.Setting.Conjugation.Classes

/-!
# Integrated fibre pairings on the full form domains

Read representatives in the real bundle's orthonormal coordinates.
For the second derivative target both indices contribute a factor of
the inverse metric, with no factor depending on the rank.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate Topology Manifold Bundle ContDiff
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace Plane.Comparable

variable {c : ℝ} (P : Comparable c)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def twoPair (x : X) (s t : Fin 2 → Fin 2 → E) : ℂ :=
  ∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) * P.formPair x (s i) (t j)

theorem twoPair_read (x : X) (s t : Fin 2 → Fin 2 → E) :
    P.twoPair x s t =
      ∑ a, P.formPair x (fun i => transform (P.read x) (s i) a)
        (fun j => transform (P.read x) (t j) a) := by
  let f (i j a : Fin 2) := ((P.matrix x)⁻¹ i j : ℂ) *
    ⟪transform (P.read x) (t j) a,transform (P.read x) (s i) a⟫_ℂ
  have he (i j : Fin 2) : ((P.matrix x)⁻¹ i j : ℂ) * P.formPair x (s i) (t j) =
      ∑ a, f i j a := by
    rw [← P.orthogonal_pair,PiLp.inner_apply,Finset.mul_sum]
    rfl
  simp only [twoPair,he]
  change (∑ i, ∑ j, ∑ a, f i j a) = ∑ a, ∑ i, ∑ j, f i j a
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Plane.Comparable

namespace Plane.BundleData
open Sobolev Complexified

set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable (B : BundleData) {c : ℝ} (P : Comparable c)


def sectionRep (u : B.H P) := B.coords.representative u

def covectorRep (v : B.G P) := (B.formCoords P).representative v

theorem section_pair (u v : B.H P) :
    Integrable (fun x => ⟪B.sectionRep P v x,B.sectionRep P u x⟫_ℂ) P.μ ∧
    ⟪v,u⟫_ℂ = ∫ x, ⟪B.sectionRep P v x,B.sectionRep P u x⟫_ℂ ∂P.μ := by
  have h := B.coords.pairing (B.coords.mem_representative u) (B.coords.mem_representative v)
  rw [B.coords.classOf_representative,B.coords.classOf_representative] at h
  simpa only [B.encode,LinearIsometryEquiv.inner_map_map] using! h

theorem covector_pair (z w : B.G P) :
    Integrable (fun x => P.formPair x (B.covectorRep P z x) (B.covectorRep P w x)) P.μ ∧
    ⟪w,z⟫_ℂ = ∫ x, P.formPair x (B.covectorRep P z x) (B.covectorRep P w x) ∂P.μ := by
  let C := B.formCoords P
  have h := C.pairing (C.mem_representative z) (C.mem_representative w)
  rw [C.classOf_representative,C.classOf_representative] at h
  simpa only [C,B.form_encode_pair] using! h

theorem tensor_pair (s t : B.H₂ P) :
    Integrable (fun x => P.twoPair x (B.tensorRep P s x) (B.tensorRep P t x)) P.μ ∧
    ⟪t,s⟫_ℂ = ∫ x, P.twoPair x (B.tensorRep P s x) (B.tensorRep P t x) ∂P.μ := by
  have he := fun a => B.covector_pair P (s a) (t a)
  have heq : (fun x => P.twoPair x (B.tensorRep P s x) (B.tensorRep P t x)) =
      fun x => ∑ a, P.formPair x (B.covectorRep P (s a) x) (B.covectorRep P (t a) x) := by
    funext x
    simp only [P.twoPair_read,B.tensorRep_read,covectorRep]
  rw [heq,PiLp.inner_apply,integral_finsetSum _ (fun a _ => (he a).1)]
  exact ⟨integrable_finsetSum _ fun a _ => (he a).1,Finset.sum_congr rfl fun a _ => (he a).2⟩

theorem integrated_energy (u v : (B.testGraph P).Domain) :
    (B.closedForm P).q u v =
      ∫ x, P.formPair x (B.covectorRep P ((B.testGraph P).gradient u) x)
        (B.covectorRep P ((B.testGraph P).gradient v) x) ∂P.μ :=
  (B.closedForm_energy P u v).trans (B.covector_pair P _ _).2

theorem integrated_energy₁ (u v : (B.formGraph P).Domain) :
    (B.formClosed P).q u v =
      ∫ x, P.twoPair x (B.tensorRep P ((B.formGraph P).gradient u) x)
        (B.tensorRep P ((B.formGraph P).gradient v) x) ∂P.μ :=
  (B.formDomainEnergy P u v).trans (B.tensor_pair P _ _).2

theorem integrated_real (u v : B.realV P) :
    ((B.closedForm P).q u.val v.val).re =
      ∫ x, (P.formPair x (B.covectorRep P ((B.testGraph P).gradient u.val) x)
        (B.covectorRep P ((B.testGraph P).gradient v.val) x)).re ∂P.μ := by
  rw [B.integrated_energy]
  exact (integral_re (B.covector_pair P _ _).1).symm

end Plane.BundleData
end Curvature.Heat
