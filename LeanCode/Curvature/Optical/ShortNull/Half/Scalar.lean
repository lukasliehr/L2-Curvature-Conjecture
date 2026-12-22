import Curvature.Optical.ShortNull.Half.Encode
import Curvature.Optical.ShortNull.Half.Form

/-!
# The scalar form on ordinary square integrable classes

For `st:short-null:setting` (3), the pivot space is the space of scalar
classes for the area of the plane. The unitary of `Encode` identifies it
with the classes of the section form, so the closed form has the same
domain, energy and real structure.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat Heat.PlaneScalar
open Heat.Plane (Comparable X)
open Sobolev (L2Class Hs)

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {c : ℝ} (P : Comparable c)

/-- The scalar energy of the plane with its ordinary scalar pivot space. -/
def form : ClosedForm (Lp ℂ 2 P.μ) (V₀ P) :=
  changePivot (scalar.closedForm P) (encodeL2 P.μ).symm

theorem encodeL2_iota (u : V₀ P) :
    encodeL2 P.μ ((form P).iota u) = (scalar.testGraph P).iota u :=
  (encodeL2 P.μ).apply_symm_apply _

/-- The class in the pivot space is the one read in the Fourier chart. -/
theorem form_value (u : V₀ P) : ⇑((form P).iota u) =ᵐ[volume] value P u := by
  have h := encodeL2_ae ((form P).iota u)
  rw [encodeL2_iota] at h
  filter_upwards [P.ae_iff.mp h,value_ae P u] with x hx hy
  exact (encode x).injective (hx.symm.trans hy)

/-- The energy of the scalar connection with its area. -/
theorem form_q : (form P).q = q₀ P :=
  (changePivot_q _ _).trans (scalar.closedForm_q P)

theorem form_lift (f : Test) : ⇑((form P).iota (lift P f)) =ᵐ[P.μ] f := by
  refine P.ae_iff.mpr ((form_value P _).trans ?_)
  have he : value P (lift P f) = chart.read (chart.core f) :=
    congrArg chart.read (chartEquiv_lift P f)
  rw [he]
  exact chart.value f

/-- The squared form norm is the mass plus the integral of the squared gradient length. -/
theorem form_norm_sq (u : V₀ P) :
    ‖u‖^2 = ‖(form P).iota u‖^2 + (∫ x, integrand P u u x ∂P.μ).re := by
  rw [← (area_pair P u u).2,← form_q]
  exact (form P).norm_sq u

/-- Pointwise conjugation is the real structure of the form. -/
def realForm : (form P).Conjugation where
  ambient := Heat.Conjugation.scalar.l2 P.μ
  form := reflection P
  commutes u := by
    apply Lp.ext
    filter_upwards [Heat.Conjugation.scalar.onLp_ae ((form P).iota u),
      P.ae_iff.mpr (form_value P u),P.ae_iff.mpr (form_value P ((reflection P).J u)),
      P.ae_iff.mpr (value_conj P u)] with x h₁ h₂ h₃ h₄
    rw [h₃,h₄,← h₂]
    exact h₁

end Curvature.Optical.ShortNull
