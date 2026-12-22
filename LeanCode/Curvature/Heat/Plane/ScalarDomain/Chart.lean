import Curvature.Heat.Plane.ScalarDomain.Comparison
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Scalar form domain and the Fourier H¹ space

For `st:heat-a:scalar-domain`, both extension maps agree on a
common dense space of compact tests. To identify their values and
derivatives in the original fibre coordinates, use almost everywhere
convergence of subsequences. No regularity of the auxiliary Borel
orthonormal frame is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Heat.PlaneScalar

open Plane (Comparable X Rows)
open Sobolev (L2Class Hs Gradient axis HasWeakGradient)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {c : ℝ} (P : Comparable c)

private def toChart : V₀ P →L[ℂ] Hs 1 2 ℂ := chart.core.extendOfNorm (lift P)
private def fromChart : Hs 1 2 ℂ →L[ℂ] V₀ P := (lift P).extendOfNorm chart.core

private theorem toChart_lift (f : Test) : toChart P (lift P f) = chart.core f :=
  LinearMap.extendOfNorm_eq (completion P).2.1 ⟨c,fun t => (core_bounds P t).1⟩ f

private theorem fromChart_core (f : Test) : fromChart P (chart.core f) = lift P f :=
  LinearMap.extendOfNorm_eq chart.dense ⟨c,fun t => (core_bounds P t).2⟩ f

def chartEquiv : V₀ P ≃L[ℂ] Hs 1 2 ℂ :=
  ContinuousLinearEquiv.equivOfInverse (toChart P) (fromChart P)
    (fun u => (completion P).2.1.induction_on u
      (isClosed_eq ((fromChart P).continuous.comp (toChart P).continuous) continuous_id)
      (fun f => (congrArg (fromChart P) (toChart_lift P f)).trans (fromChart_core P f)))
    (fun v => chart.dense.induction_on v
      (isClosed_eq ((toChart P).continuous.comp (fromChart P).continuous) continuous_id)
      (fun f => (congrArg (toChart P) (fromChart_core P f)).trans (toChart_lift P f)))

theorem chartEquiv_lift (f : Test) : chartEquiv P (lift P f) = chart.core f :=
  toChart_lift P f

theorem chartEquiv_bound (u : V₀ P) : ‖chartEquiv P u‖ ≤ c * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (f := chart.core) (completion P).2.1 c
    (fun f => (core_bounds P f).1) u

theorem chartEquiv_symm_bound (v : Hs 1 2 ℂ) : ‖(chartEquiv P).symm v‖ ≤ c * ‖v‖ :=
  LinearMap.norm_extendOfNorm_apply_le (f := lift P) chart.dense c (fun f => (core_bounds P f).2) v

def value : V₀ P →L[ℂ] L2Class 2 ℂ :=
  (Hs.physical zero_le_one).comp (chartEquiv P).toContinuousLinearMap

def differential (u : V₀ P) : L2Class 2 (Gradient 2 ℂ) := chart.grad (chartEquiv P u)

theorem value_injective : Function.Injective (value P) :=
  (Hs.physical_injective zero_le_one).comp (chartEquiv P).injective

theorem value_range :
    range (value P) = range (Hs.physical (d := 2) (E := ℂ) zero_le_one) := by
  change range (Hs.physical zero_le_one ∘ chartEquiv P) = _
  rw [range_comp,(chartEquiv P).surjective.range_eq,image_univ]

theorem weak (u : V₀ P) : HasWeakGradient ⊤ (value P u) (differential P u) :=
  chart.weak (chartEquiv P u)

private theorem limit_eq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (a : V₀ P → Lp E 2 P.μ) (b : V₀ P → L2Class 2 F)
    (ha : Continuous a) (hb : Continuous b)
    (M : X → F → E) (hM : ∀ x, Continuous (M x))
    (h : ∀ f : Test, ⇑(a (lift P f)) =ᵐ[volume] fun x => M x (b (lift P f) x))
    (u : V₀ P) : ⇑(a u) =ᵐ[volume] fun x => M x (b u x) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp ((completion P).2.1 u)
  have he (n) : ⇑(a (v n)) =ᵐ[volume] fun x => M x (b (v n) x) := by
    obtain ⟨f,hf⟩ := hv n
    rw [← hf]
    exact h f
  obtain ⟨k,hk,h₁⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((ha.tendsto u).comp ht)).exists_seq_tendsto_ae
  obtain ⟨l,hl,h₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (((hb.tendsto u).comp ht).comp
      hk.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [P.ae_iff.mp h₁,h₂,ae_all_iff.mpr he] with x hx hy he'
  exact tendsto_nhds_unique (hx.comp hl.tendsto_atTop)
    ((((hM x).tendsto _).comp hy).congr fun n => (he' (k (l n))).symm)

theorem value_ae (u : V₀ P) :
    ⇑((scalar.testGraph P).iota u) =ᵐ[volume] fun x => encode x (value P u x) := by
  refine limit_eq P (scalar.testGraph P).iota (value P)
    (scalar.testGraph P).iota.continuous (value P).continuous
    (fun x => encode x) (fun x => (encode x).continuous) (fun f => ?_) u
  have he : value P (lift P f) = chart.read (chart.core f) :=
    congrArg chart.read (chartEquiv_lift P f)
  rw [he]
  exact core_value P f

theorem differential_ae (u : V₀ P) :
    ⇑((scalar.testGraph P).gradient u) =ᵐ[volume] fun x => encodeD P x (differential P u x) := by
  refine limit_eq P (scalar.testGraph P).gradient (differential P)
    (scalar.testGraph P).gradient.continuous (chart.grad_continuous.comp (chartEquiv P).continuous)
    (encodeD P) (encodeD_continuous P) (fun f => ?_) u
  rw [differential,chartEquiv_lift]
  exact core_gradient P f

theorem norm_bounds (u : V₀ P) :
    (c⁻¹)^2 * (‖value P u‖^2 + ‖differential P u‖^2) ≤ ‖u‖^2 ∧
    ‖u‖^2 ≤ c^2 * (‖value P u‖^2 + ‖differential P u‖^2) := by
  have h := graph_bounds_sq P u (chartEquiv P u) (value_ae P u) (differential_ae P u)
  rw [chart.identity] at h
  exact h

end Curvature.Heat.PlaneScalar
