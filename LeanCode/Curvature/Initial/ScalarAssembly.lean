import Curvature.Initial.ScalarAssembly.Operator
import Curvature.Initial.ScalarAssembly.Partitions
import Curvature.Initial.ScalarAssembly.Dyadic

/-!
# Scalar assembly setting

Definition 63.3, `st:scalar-assembly:setting`. The spectral space
is the full ball-supported domain of Definition 66.1. No comparison
predicate (A1)–(A3) is used for the operator or the angular cutoffs.
In particular the scalar output is not assumed to be in spatial L².
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field)
open Coarea.Polar (radial)

def inverse (h : D) := Fourier.Normalization.representative 1 (⇑h.val)

theorem inverse_spec (h : D) : Continuous (inverse h) ∧
    ⇑(FIO.frequency.symm h.val) =ᵐ[volume] inverse h := by
  have he := (Coercivity.scalar_integrals (Bounds.integrable h) (Lp.memLp h.val)).2
  rw [Lp.toLp_coeFn] at he
  exact he

theorem Phase.integral_spec {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {b : Space × Sphere → E} (hb : Bounded b) (h : D)
    {f : Space → ℂ} (hf : Measurable f) (he : f =ᵐ[volume] h.val) :
    Angular.σ (exceptional f) = 0 ∧
    (∀ x w, w ∉ exceptional f → Integrable (rayKernel (p u σ) b f x w) radial) ∧
    (∀ x, Integrable (ray (p u σ) b f x) Angular.σ) ∧
    a.T σ hb h = polar (p u σ) b f ∧ Measurable (a.T σ hb h) ∧
    (∀ x, ‖a.T σ hb h x‖ ≤ Differentiate.normalization * amplitudeSup b * ∫ ξ, ‖h.val ξ‖) ∧
    ((∀ w, Continuous (fun x => b (x,w))) → Continuous (a.T σ hb h)) := by
  have hi := (Bounds.integrable h).congr he.symm
  have hv := (a.signed σ).smooth.continuous.measurable
  exact ⟨(exceptional_null hf hi).2,
    fun x _ hw => rayKernel_integrable hv hb hf x (lt_top_iff_ne_top.mpr hw),
    ray_integrable hv hb hf hi,a.polar_value σ hb h hf he,a.T_borel σ hb h,
    a.T_bound σ hb h,fun hc => a.T_continuous σ hb hc h⟩

end Curvature.Initial.ScalarAssembly
