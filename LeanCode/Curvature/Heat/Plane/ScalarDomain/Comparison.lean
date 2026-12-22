import Curvature.Heat.PlaneScalar
import Curvature.Fourier.HyperplaneTrace.Model
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Comparing scalar test graphs on a uniformly comparable plane

For `st:heat-a:scalar-domain`, keep the actual orthonormal coordinates
of the scalar bundle in both components of the closed graph. The
density and the change of the covector slot each contribute at most
one factor of c to the squared norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Heat.PlaneScalar

open Plane (Comparable X Rows)
open Sobolev (L2Class Hs Gradient axis)
open Fourier.HyperplaneTrace (complexModel)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {c : ℝ} (P : Comparable c)

/-- The standard Fourier realization, with its weak gradient and compact core. -/
abbrev chart := complexModel 2 ℂ

def encode (x : X) : ℂ ≃ₗᵢ[ℂ] scalar.ModelC := identify.trans (scalar.iso x)

def encodeD (x : X) (v : Gradient 2 ℂ) : Rows scalar.ModelC :=
  P.orthogonal x scalar.ModelC (fun i => encode x (v i))

theorem encodeD_continuous (x : X) : Continuous (encodeD P x) :=
  (P.orthogonal x scalar.ModelC).toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_pi fun i => (encode x).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i))

theorem encodeD_pair (x : X) (v w : Gradient 2 ℂ) :
    ⟪encodeD P x w,encodeD P x v⟫_ℂ =
      ∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) * (v i * conj (w j)) := by
  rw [← P.scalar_pair,encodeD,encodeD,P.orthogonal_pair]
  simp only [Plane.Comparable.formPair,LinearIsometryEquiv.inner_map_map]

theorem core_value (f : Test) :
    ⇑((scalar.testGraph P).iota (lift P f)) =ᵐ[volume]
      fun x => encode x (chart.read (chart.core f) x) := by
  filter_upwards [P.ae_iff.mp (scalar.testClassLp_ae P 2 (tests f)),chart.value f] with x hx he
  rw [he]
  exact hx

theorem core_gradient (f : Test) :
    ⇑((scalar.testGraph P).gradient (lift P f)) =ᵐ[volume]
      fun x => encodeD P x (chart.grad (chart.core f) x) := by
  filter_upwards [P.ae_iff.mp (scalar.formTestClassLp_ae P 2 (scalar.testDeriv (tests f))),
    chart.classical f] with x hx he
  rw [he]
  refine hx.trans (congrArg (P.orthogonal x scalar.ModelC) ?_)
  exact funext fun i => congrArg (scalar.iso x) (cov f x i)

private theorem area_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : Lp E 2 P.μ) :
    Integrable (fun x => P.ρ x * ‖u x‖ ^ 2) volume ∧
      ‖u‖ ^ 2 = ∫ x, P.ρ x * ‖u x‖ ^ 2 := by
  have hm := P.density_smooth.continuous.measurable.ennreal_ofReal
  have hf : ∀ᵐ x ∂volume, ENNReal.ofReal (P.ρ x) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)
  have he : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂P.μ := by
    rw [@norm_sq_eq_re_inner ℂ,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
    exact integral_congr_ae (.of_forall fun x => (@norm_sq_eq_re_inner ℂ _ _ _ _ (u x)).symm)
  have hw := (integrable_withDensity_iff_integrable_smul' hm hf).mp hi
  have ha := integral_withDensity_eq_integral_toReal_smul hm hf (fun x => ‖u x‖ ^ 2)
  simp only [ENNReal.toReal_ofReal (P.density_pos _).le,smul_eq_mul] at hw ha
  exact ⟨hw,he.trans ha⟩

private theorem bounds_sq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (u : Lp E 2 P.μ) (v : L2Class 2 F)
    (h : ∀ᵐ x ∂volume, c⁻¹ * ‖v x‖ ^ 2 ≤ ‖u x‖ ^ 2 ∧ ‖u x‖ ^ 2 ≤ c * ‖v x‖ ^ 2) :
    (c⁻¹)^2 * ‖v‖^2 ≤ ‖u‖^2 ∧ ‖u‖^2 ≤ c^2 * ‖v‖^2 := by
  obtain ⟨hi,he⟩ := area_sq P u
  rw [he,Sobolev.l2_norm_sq,← integral_const_mul,← integral_const_mul]
  have hv := Sobolev.l2_sq_integrable v
  constructor
  · refine integral_mono_ae (hv.const_mul _) hi (h.mono fun x hx => ?_)
    dsimp only
    rw [sq (c⁻¹),mul_assoc]
    exact mul_le_mul (P.density x).1 hx.1 (mul_nonneg (inv_nonneg.mpr P.pos.le)
      (sq_nonneg _)) (P.density_pos x).le
  · refine integral_mono_ae hi (hv.const_mul _) (h.mono fun x hx => ?_)
    dsimp only
    rw [sq c,mul_assoc]
    exact mul_le_mul (P.density x).2 hx.2 (sq_nonneg _) P.pos.le

theorem graph_bounds_sq (u : V₀ P) (v : Hs 1 2 ℂ)
    (hu : ⇑((scalar.testGraph P).iota u) =ᵐ[volume] fun x => encode x (chart.read v x))
    (hg : ⇑((scalar.testGraph P).gradient u) =ᵐ[volume] fun x => encodeD P x (chart.grad v x)) :
    (c⁻¹)^2 * ‖v‖^2 ≤ ‖u‖^2 ∧ ‖u‖^2 ≤ c^2 * ‖v‖^2 := by
  have ha := bounds_sq P ((scalar.testGraph P).iota u) (chart.read v) (hu.mono fun x hx => by
    rw [hx,LinearIsometryEquiv.norm_map]
    exact ⟨mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ P.one_le),
      le_mul_of_one_le_left (sq_nonneg _) P.one_le⟩)
  have hd := bounds_sq P ((scalar.testGraph P).gradient u) (chart.grad v) (hg.mono fun x hx => by
    rw [hx,PiLp.norm_sq_eq_of_L2 _ (chart.grad v x)]
    have hh := P.form_comparison x (fun i => encode x (chart.grad v x i))
    simp only [LinearIsometryEquiv.norm_map] at hh
    exact hh)
  rw [(scalar.testGraph P).norm_sq,chart.identity,mul_add,mul_add]
  exact ⟨add_le_add ha.1 hd.1,add_le_add ha.2 hd.2⟩

theorem core_bounds (f : Test) :
    ‖chart.core f‖ ≤ c * ‖lift P f‖ ∧ ‖lift P f‖ ≤ c * ‖chart.core f‖ := by
  obtain ⟨hl,hr⟩ := graph_bounds_sq P (lift P f) (chart.core f) (core_value P f) (core_gradient P f)
  rw [inv_pow,inv_mul_le_iff₀ (pow_pos P.pos 2),← mul_pow] at hl
  rw [← mul_pow] at hr
  exact ⟨le_of_sq_le_sq hl (mul_nonneg P.pos.le (norm_nonneg _)),
    le_of_sq_le_sq hr (mul_nonneg P.pos.le (norm_nonneg _))⟩

end Curvature.Heat.PlaneScalar
