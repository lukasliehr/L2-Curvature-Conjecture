import Curvature.Heat.Plane.ScalarDomain.Conjugation
import Curvature.Heat.Plane.Parts.Partial

/-!
# Scalar form domain of a uniformly comparable plane

Lemma `st:heat-a:scalar-domain`. The two Hilbert completions consist
of the same a.e. classes. The coordinate differential is the weak
gradient in the Fourier chart, with the original area and covector
metric in the energy. The complex form is linear in its first argument.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Heat.PlaneScalar

open Plane (Comparable X)
open Sobolev (L2Class Hs Gradient HasWeakGradient)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {c : ℝ} (P : Comparable c)

/-- The range assertion uses the original scalar section, even when
the auxiliary measurable orthonormal frame varies with the point. -/
theorem domain_iff (f : X → ℂ) :
    (∃ u : V₀ P, ⇑((scalar.testGraph P).iota u) =ᵐ[P.μ] scalar.coords.encode (sectionOf f)) ↔
      ∃ v : Hs 1 2 ℂ, ⇑(Hs.physical zero_le_one v) =ᵐ[volume] f := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨chartEquiv P u,?_⟩
    filter_upwards [value_ae P u,P.ae_iff.mp hu] with x hx hy
    exact (encode x).injective (hx.symm.trans hy)
  · rintro ⟨v,hv⟩
    let u := (chartEquiv P).symm v
    have hu : value P u = Hs.physical zero_le_one v :=
      congrArg (Hs.physical zero_le_one) ((chartEquiv P).apply_symm_apply _)
    refine ⟨u,P.ae_iff.mpr ((value_ae P u).trans ?_)⟩
    rw [hu]
    exact hv.mono fun x hx => congrArg (encode x) hx

/-- The measured one-form has precisely the coordinate partials of
the scalar, prior to orthonormalization of its covector slot. -/
theorem weak_differential (u : V₀ P) :
    HasWeakGradient ⊤ (value P u) (differential P u) ∧
    ⇑((scalar.testGraph P).gradient u) =ᵐ[P.μ]
      (scalar.formCoords P).encode (fun x i => identify (differential P u x i)) :=
  ⟨weak P u,P.ae_iff.mpr (differential_ae P u)⟩

def integrand (u v : V₀ P) (x : X) :=
  ∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) *
    (differential P u x i * conj (differential P v x j))

theorem area_pair (u v : V₀ P) :
    Integrable (integrand P u v) P.μ ∧ q₀ P u v = ∫ x, integrand P u v x ∂P.μ := by
  let G := (scalar.testGraph P).gradient
  have he : (fun x => ⟪G v x,G u x⟫_ℂ) =ᵐ[P.μ] integrand P u v := by
    refine P.ae_iff.mpr ?_
    filter_upwards [differential_ae P u,differential_ae P v] with x hx hy
    exact (congrArg₂ (inner ℂ) hy hx).trans (encodeD_pair P x _ _)
  exact ⟨(L2.integrable_inner (G v) (G u)).congr he,
    (L2.inner_def (G v) (G u)).trans (integral_congr_ae he)⟩

theorem weighted_integrable (u v : V₀ P) :
    Integrable (fun x => (P.ρ x : ℂ) * integrand P u v x) volume := by
  have hm := P.density_smooth.continuous.measurable.ennreal_ofReal
  have hf : ∀ᵐ x ∂volume, ENNReal.ofReal (P.ρ x) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul' hm hf).mp (area_pair P u v).1
  simpa only [ENNReal.toReal_ofReal (P.density_pos _).le,Complex.real_smul] using hi

theorem energy_formula (u v : V₀ P) :
    q₀ P u v = ∫ x, (P.ρ x : ℂ) * ∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) *
      (differential P u x i * conj (differential P v x j)) :=
  (area_pair P u v).2.trans (P.integral _)

/-- Both bounds are in the same Fourier norm, with no derivative
constant for the metric. In particular at c = 1 they are equalities. -/
theorem scalar_domain (u : V₀ P) :
    (value P u = Hs.physical zero_le_one (chartEquiv P u)) ∧
    HasWeakGradient ⊤ (value P u) (differential P u) ∧
    ‖chartEquiv P u‖^2 = ‖value P u‖^2 + ‖differential P u‖^2 ∧
    (c⁻¹)^2 * (‖value P u‖^2 + ‖differential P u‖^2) ≤ ‖u‖^2 ∧
    ‖u‖^2 ≤ c^2 * (‖value P u‖^2 + ‖differential P u‖^2) :=
  ⟨rfl,weak P u,chart.identity _,norm_bounds P u⟩

end Curvature.Heat.PlaneScalar
