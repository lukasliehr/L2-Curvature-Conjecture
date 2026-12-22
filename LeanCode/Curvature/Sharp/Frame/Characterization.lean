import Curvature.Sharp.Frame.Weak
import Curvature.Sharp.Frame.Core
import Curvature.Sharp.Frame.Pure

/-!
# Real weak-gradient characterization in the geometric completion

Test arbitrary metric L² values and covectors by the integrated
real pairings with smooth compact real covectors. The adjoint uses
the metric trace, including the derivative of the old covector slot.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000
namespace Leaf
variable {K : ℝ} (L : Leaf K)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

open Heat.Plane (BundleData)

def Weak (u : L.Pivot r) (w : L.Covectors r) : Prop :=
  (L.bundle r).WeakReal L.P (L.realIso r u) w

theorem weak_domain {u : L.Pivot r} {w : L.Covectors r} (h : L.Weak u w) :
    ∃ v : L.Space r, L.include₁ r v = u ∧ L.gradient₁ r v = w ∧
      ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  obtain ⟨v,hv,hw,hn⟩ := (L.bundle r).weak_real_domain L.P h
  have he : L.include₁ r v = u := (L.realIso r).injective
    ((L.include₁_apply r v).trans (Subtype.ext hv))
  have ha : L.gradient₁ r v = w := Subtype.ext hw
  exact ⟨v,he,ha,hn.trans (congrArg (fun a : ℝ => a^2 + ‖w.val‖^2) ((L.realIso r).norm_map u))⟩

set_option maxHeartbeats 1300000 in
theorem weak_iff {u : L.Pivot r} {w : L.Covectors r} :
    L.Weak u w ↔ ∃ v : L.Space r, L.include₁ r v = u ∧ L.gradient₁ r v = w := by
  constructor
  · intro h
    obtain ⟨v,hv,hw,_⟩ := L.weak_domain h
    exact ⟨v,hv,hw⟩
  rintro ⟨v,hv,hw⟩
  subst u
  subst w
  unfold Weak
  rw [L.include₁_apply]
  exact fun z _ => congrArg Complex.re ((L.bundle r).weak_gradient L.P v.val z)

theorem weak_integral {u : L.Pivot r} {w : L.Covectors r}
    (h : ∀ z : (L.bundle r).formTests, (∀ x i, Heat.Plane.Fibre.imag (z.val x i) = 0) →
      (∫ x, (L.P.formPair x ((L.bundle r).covectorRep L.P w.val x) (z.val x)).re ∂L.P.μ) =
      ∫ x, (⟪(L.bundle r).formalAdjoint L.P z.val x,L.pureSection u x⟫_ℂ).re ∂L.P.μ) :
    L.Weak u w := by
  intro z hz
  let B := L.bundle r
  have h₁ := (B.formCoords L.P).pairing ((B.formCoords L.P).mem_representative w.val)
    (B.form_test_mem L.P 2 z)
  rw [Heat.Plane.Coordinates.classOf_representative] at h₁
  simp only [B.form_encode_pair] at h₁
  have hu := (L.pure_mem u).mpr ⟨(Lp.stronglyMeasurable _).measurable,Lp.memLp _⟩
  have h₂ := B.coords.pairing hu (B.test_mem L.P 2 (B.adjoint L.P z))
  simp only [B.encode,LinearIsometryEquiv.inner_map_map] at h₂
  exact (congrArg Complex.re h₁.2).trans ((integral_re h₁.1).symm.trans
    ((h z ((B.reflectFormTest_fixed z).mp hz)).trans
      ((integral_re h₂.1).trans (congrArg Complex.re h₂.2.symm))))

end Leaf
end Curvature.Sharp.Frame
